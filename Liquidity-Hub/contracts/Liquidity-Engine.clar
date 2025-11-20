;; AUTOMATED MARKET MAKER (AMM) SMART CONTRACT
;; A decentralized exchange protocol enabling trustless token swaps through 
;; liquidity pools with automated price discovery and liquidity rewards

;; TRAIT DEFINITIONS - SIP-010 FUNGIBLE TOKEN STANDARD
(define-trait sip010-ft-trait
  (
    (transfer (uint principal principal (optional (buff 34))) (response bool uint))
    (get-name () (response (string-ascii 32) uint))
    (get-symbol () (response (string-ascii 32) uint))
    (get-decimals () (response uint uint))
    (get-balance (principal) (response uint uint))
    (get-total-supply () (response uint uint))
    (get-token-uri () (response (optional (string-utf8 256)) uint))
  )
)

;; CONTRACT CONSTANTS - OWNERSHIP & ACCESS CONTROL
(define-constant CONTRACT-DEPLOYER tx-sender)

;; ERROR CODES - COMPREHENSIVE ERROR HANDLING
(define-constant ERR-UNAUTHORIZED-ACCESS (err u100))
(define-constant ERR-INSUFFICIENT-TOKEN-BALANCE (err u101))
(define-constant ERR-INADEQUATE-POOL-LIQUIDITY (err u102))
(define-constant ERR-INVALID-SWAP-AMOUNT (err u103))
(define-constant ERR-EXCESSIVE-PRICE-SLIPPAGE (err u104))
(define-constant ERR-LIQUIDITY-POOL-NOT-FOUND (err u105))
(define-constant ERR-LIQUIDITY-POOL-EXISTS (err u106))
(define-constant ERR-TOKEN-NOT-WHITELISTED (err u107))
(define-constant ERR-ZERO-LIQUIDITY-PROVIDED (err u108))
(define-constant ERR-CONTRACT-TEMPORARILY-PAUSED (err u109))
(define-constant ERR-IDENTICAL-TOKEN-ADDRESSES (err u110))
(define-constant ERR-MINIMUM-LIQUIDITY-NOT-MET (err u111))
(define-constant ERR-INVALID-TOKEN-CONTRACT (err u112))

;; TRADING FEE CONFIGURATION
(define-constant TRADING-FEE-BASIS-POINTS u30)        ;; 0.3% trading fee
(define-constant BASIS-POINTS-DENOMINATOR u10000)     ;; 100% = 10000 basis points
(define-constant MINIMUM-LIQUIDITY-LOCK u1000)        ;; Prevent division by zero

;; CONTRACT STATE VARIABLES - GLOBAL STATE MANAGEMENT
(define-data-var exchange-protocol-paused bool false)
(define-data-var total-active-pools uint u0)
(define-data-var accumulated-protocol-fees uint u0)

;; DATA STORAGE MAPS - CORE DATA STRUCTURES
;; Core liquidity pool data structure
(define-map trading-pair-pools 
  { primary-token: principal, secondary-token: principal }
  { 
    primary-token-reserves: uint,
    secondary-token-reserves: uint,
    total-liquidity-shares: uint,
    pool-creation-height: uint,
    last-interaction-height: uint
  }
)

;; Individual liquidity provider positions
(define-map liquidity-provider-positions
  { provider-address: principal, primary-token: principal, secondary-token: principal }
  { 
    owned-liquidity-shares: uint,
    initial-deposit-height: uint
  }
)

;; Token whitelist for security
(define-map whitelisted-trading-tokens principal bool)

;; Pool existence tracking for efficient lookups
(define-map active-trading-pairs 
  { primary-token: principal, secondary-token: principal } 
  bool
)

;; Protocol fee collection per token
(define-map collected-protocol-fees principal uint)

;; UTILITY FUNCTIONS - MATHEMATICAL OPERATIONS
;; Calculate square root using iterative Newton's method approximation
;; Uses 7 iterations for precision without circular dependencies
(define-private (compute-square-root (input-number uint))
  (if (<= input-number u1)
    input-number
    (begin
      (let ((current-guess (/ input-number u2)))
        (let ((iteration-1 (/ (+ current-guess (/ input-number current-guess)) u2)))
          (let ((iteration-2 (/ (+ iteration-1 (/ input-number iteration-1)) u2)))
            (let ((iteration-3 (/ (+ iteration-2 (/ input-number iteration-2)) u2)))
              (let ((iteration-4 (/ (+ iteration-3 (/ input-number iteration-3)) u2)))
                (let ((iteration-5 (/ (+ iteration-4 (/ input-number iteration-4)) u2)))
                  (let ((final-result (/ (+ iteration-5 (/ input-number iteration-5)) u2)))
                    final-result
                  )
                )
              )
            )
          )
        )
      )
    )
  )
)

;; Create standardized token pair key with consistent ordering
;; Ensures the same pair key regardless of input token order
(define-private (create-standardized-pair-key 
  (first-token principal) 
  (second-token principal))
  (if (is-eq first-token second-token)
    { primary-token: first-token, secondary-token: second-token }
    (if (< (hash160 (concat 
                      (unwrap-panic (to-consensus-buff? first-token)) 
                      (unwrap-panic (to-consensus-buff? second-token))))
           (hash160 (concat 
                      (unwrap-panic (to-consensus-buff? second-token)) 
                      (unwrap-panic (to-consensus-buff? first-token)))))
      { primary-token: first-token, secondary-token: second-token }
      { primary-token: second-token, secondary-token: first-token }
    )
  )
)

;; Calculate output amount using constant product formula (x * y = k)
;; Applies trading fees to maintain protocol sustainability
(define-private (calculate-swap-output-amount 
  (input-token-amount uint) 
  (input-reserve-amount uint) 
  (output-reserve-amount uint))
  (let (
    (input-amount-after-fees (* input-token-amount 
                               (- BASIS-POINTS-DENOMINATOR TRADING-FEE-BASIS-POINTS)))
    (calculation-numerator (* input-amount-after-fees output-reserve-amount))
    (calculation-denominator (+ (* input-reserve-amount BASIS-POINTS-DENOMINATOR) 
                                input-amount-after-fees))
  )
    (/ calculation-numerator calculation-denominator)
  )
)

;; Helper function to get minimum of two uint values
(define-private (get-minimum-value (value-a uint) (value-b uint))
  (if (<= value-a value-b)
    value-a
    value-b
  )
)

;; Calculate liquidity shares for deposits
;; Uses geometric mean for initial deposits, proportional calculation for subsequent deposits
(define-private (calculate-liquidity-share-amount 
  (deposit-amount-a uint) 
  (deposit-amount-b uint) 
  (current-reserve-a uint) 
  (current-reserve-b uint) 
  (existing-total-shares uint))
  (if (is-eq existing-total-shares u0)
    ;; Initial liquidity: geometric mean minus minimum lock
    (- (compute-square-root (* deposit-amount-a deposit-amount-b)) 
       MINIMUM-LIQUIDITY-LOCK)
    ;; Subsequent liquidity: proportional to existing shares
    (get-minimum-value 
      (/ (* deposit-amount-a existing-total-shares) current-reserve-a)
      (/ (* deposit-amount-b existing-total-shares) current-reserve-b)
    )
  )
)

;; Validate that a principal is a valid contract
(define-private (is-valid-contract (contract-principal principal))
  (is-standard contract-principal)
)

;; EVENT LOGGING FUNCTIONS - TRANSACTION TRACKING
;; Emit event for successful token swaps
(define-private (emit-token-swap-event 
  (trader-address principal) 
  (input-token principal) 
  (output-token principal) 
  (input-amount uint) 
  (output-amount uint))
  (print {
    event-type: "successful-token-swap",
    trader: trader-address,
    token-sold: input-token,
    token-bought: output-token,
    amount-sold: input-amount,
    amount-received: output-amount,
    transaction-height: stacks-block-height,
    timestamp: stacks-block-height
  })
)

;; Emit event for liquidity pool modifications (add/remove/create)
(define-private (emit-liquidity-modification-event 
  (provider-address principal) 
  (token-a principal) 
  (token-b principal) 
  (amount-a uint) 
  (amount-b uint) 
  (liquidity-shares uint) 
  (operation-type (string-ascii 20)))
  (print {
    event-type: "liquidity-pool-modification",
    liquidity-provider: provider-address,
    primary-token: token-a,
    secondary-token: token-b,
    primary-amount: amount-a,
    secondary-amount: amount-b,
    liquidity-shares-affected: liquidity-shares,
    operation: operation-type,
    transaction-height: stacks-block-height
  })
)

;; READ-ONLY QUERY FUNCTIONS - PUBLIC DATA ACCESS
;; Get comprehensive information about a trading pair pool
(define-read-only (get-trading-pair-information 
  (first-token principal) 
  (second-token principal))
  (let ((standardized-pair-key (create-standardized-pair-key first-token second-token)))
    (map-get? trading-pair-pools standardized-pair-key)
  )
)

;; Get liquidity provider's position in a specific pool
(define-read-only (get-liquidity-provider-position 
  (provider-address principal) 
  (first-token principal) 
  (second-token principal))
  (let ((standardized-pair-key (create-standardized-pair-key first-token second-token)))
    (default-to 
      { owned-liquidity-shares: u0, initial-deposit-height: u0 }
      (map-get? liquidity-provider-positions { 
        provider-address: provider-address, 
        primary-token: (get primary-token standardized-pair-key), 
        secondary-token: (get secondary-token standardized-pair-key) 
      })
    )
  )
)

;; Estimate output amount for a given swap without executing it
(define-read-only (estimate-swap-output 
  (input-token principal) 
  (output-token principal) 
  (input-amount uint))
  (let (
    (standardized-pair-key (create-standardized-pair-key input-token output-token))
    (pool-information (unwrap! (map-get? trading-pair-pools standardized-pair-key) 
                                ERR-LIQUIDITY-POOL-NOT-FOUND))
    (is-input-token-primary (is-eq input-token (get primary-token standardized-pair-key)))
  )
    (if is-input-token-primary
      (ok (calculate-swap-output-amount 
            input-amount 
            (get primary-token-reserves pool-information) 
            (get secondary-token-reserves pool-information)))
      (ok (calculate-swap-output-amount 
            input-amount 
            (get secondary-token-reserves pool-information) 
            (get primary-token-reserves pool-information)))
    )
  )
)

;; Check if a trading pair exists
(define-read-only (check-trading-pair-exists 
  (first-token principal) 
  (second-token principal))
  (let ((standardized-pair-key (create-standardized-pair-key first-token second-token)))
    (default-to false (map-get? active-trading-pairs standardized-pair-key))
  )
)

;; Verify if a token is whitelisted for trading
(define-read-only (verify-token-whitelisted (token-contract principal))
  (default-to false (map-get? whitelisted-trading-tokens token-contract))
)

;; Get overall exchange protocol status and statistics
(define-read-only (get-exchange-protocol-status)
  {
    is-paused: (var-get exchange-protocol-paused),
    total-pools: (var-get total-active-pools),
    protocol-fees: (var-get accumulated-protocol-fees)
  }
)

;; ADMINISTRATIVE FUNCTIONS - PROTOCOL MANAGEMENT
;; Add a token to the whitelist for trading
(define-public (add-token-to-whitelist (token-contract principal))
  (begin
    (asserts! (is-eq tx-sender CONTRACT-DEPLOYER) ERR-UNAUTHORIZED-ACCESS)
    (asserts! (is-valid-contract token-contract) ERR-INVALID-TOKEN-CONTRACT)
    (ok (map-set whitelisted-trading-tokens token-contract true))
  )
)

;; Remove a token from the trading whitelist
(define-public (remove-token-from-whitelist (token-contract principal))
  (begin
    (asserts! (is-eq tx-sender CONTRACT-DEPLOYER) ERR-UNAUTHORIZED-ACCESS)
    (asserts! (is-valid-contract token-contract) ERR-INVALID-TOKEN-CONTRACT)
    (ok (map-set whitelisted-trading-tokens token-contract false))
  )
)

;; Pause all exchange protocol operations
(define-public (pause-exchange-protocol)
  (begin
    (asserts! (is-eq tx-sender CONTRACT-DEPLOYER) ERR-UNAUTHORIZED-ACCESS)
    (var-set exchange-protocol-paused true)
    (ok true)
  )
)

;; Resume exchange protocol operations
(define-public (resume-exchange-protocol)
  (begin
    (asserts! (is-eq tx-sender CONTRACT-DEPLOYER) ERR-UNAUTHORIZED-ACCESS)
    (var-set exchange-protocol-paused false)
    (ok true)
  )
)

;; Withdraw accumulated protocol fees
(define-public (withdraw-accumulated-protocol-fees 
  (token-contract <sip010-ft-trait>) 
  (withdrawal-amount uint))
  (let (
    (token-principal (contract-of token-contract))
  )
    (asserts! (is-eq tx-sender CONTRACT-DEPLOYER) ERR-UNAUTHORIZED-ACCESS)
    (asserts! (is-valid-contract token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (verify-token-whitelisted token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (let (
      (current-fee-balance (default-to u0 (map-get? collected-protocol-fees token-principal)))
    )
      (asserts! (>= current-fee-balance withdrawal-amount) ERR-INSUFFICIENT-TOKEN-BALANCE)
      (try! (as-contract (contract-call? token-contract transfer 
                                         withdrawal-amount 
                                         tx-sender 
                                         CONTRACT-DEPLOYER 
                                         none)))
      (map-set collected-protocol-fees token-principal 
               (- current-fee-balance withdrawal-amount))
      (ok withdrawal-amount)
    )
  )
)

;; CORE LIQUIDITY POOL FUNCTIONS - POOL CREATION & MANAGEMENT
;; Create a new trading pair pool with initial liquidity
(define-public (establish-new-trading-pair 
  (first-token <sip010-ft-trait>) 
  (second-token <sip010-ft-trait>) 
  (first-token-amount uint) 
  (second-token-amount uint))
  (let (
    (first-token-principal (contract-of first-token))
    (second-token-principal (contract-of second-token))
  )
    ;; Comprehensive validation checks - BEFORE using principals
    (asserts! (not (var-get exchange-protocol-paused)) ERR-CONTRACT-TEMPORARILY-PAUSED)
    (asserts! (is-valid-contract first-token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (is-valid-contract second-token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (verify-token-whitelisted first-token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (asserts! (verify-token-whitelisted second-token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (asserts! (not (is-eq first-token-principal second-token-principal)) ERR-IDENTICAL-TOKEN-ADDRESSES)
    (asserts! (> first-token-amount u0) ERR-INVALID-SWAP-AMOUNT)
    (asserts! (> second-token-amount u0) ERR-INVALID-SWAP-AMOUNT)
    
    (let (
      (standardized-pair-key (create-standardized-pair-key first-token-principal second-token-principal))
      (primary-token-contract (get primary-token (create-standardized-pair-key first-token-principal second-token-principal)))
      (secondary-token-contract (get secondary-token (create-standardized-pair-key first-token-principal second-token-principal)))
      (is-first-token-primary (is-eq first-token-principal primary-token-contract))
      (primary-deposit-amount (if (is-eq first-token-principal primary-token-contract)
                                 first-token-amount 
                                 second-token-amount))
      (secondary-deposit-amount (if (is-eq first-token-principal primary-token-contract)
                                   second-token-amount 
                                   first-token-amount))
      (initial-liquidity-shares (- (compute-square-root 
                                     (* primary-deposit-amount secondary-deposit-amount)) 
                                  MINIMUM-LIQUIDITY-LOCK))
    )
      (asserts! (is-none (map-get? trading-pair-pools standardized-pair-key)) 
                ERR-LIQUIDITY-POOL-EXISTS)
      (asserts! (> initial-liquidity-shares u0) ERR-MINIMUM-LIQUIDITY-NOT-MET)
      
      ;; Execute token transfers from liquidity provider
      (if is-first-token-primary
        (begin
          (try! (contract-call? first-token transfer 
                               primary-deposit-amount 
                               tx-sender 
                               (as-contract tx-sender) 
                               none))
          (try! (contract-call? second-token transfer 
                               secondary-deposit-amount 
                               tx-sender 
                               (as-contract tx-sender) 
                               none))
        )
        (begin
          (try! (contract-call? first-token transfer 
                               secondary-deposit-amount 
                               tx-sender 
                               (as-contract tx-sender) 
                               none))
          (try! (contract-call? second-token transfer 
                               primary-deposit-amount 
                               tx-sender 
                               (as-contract tx-sender) 
                               none))
        )
      )
      
      ;; Initialize new trading pair pool
      (map-set trading-pair-pools standardized-pair-key {
        primary-token-reserves: primary-deposit-amount,
        secondary-token-reserves: secondary-deposit-amount,
        total-liquidity-shares: (+ initial-liquidity-shares MINIMUM-LIQUIDITY-LOCK),
        pool-creation-height: stacks-block-height,
        last-interaction-height: stacks-block-height
      })
      
      ;; Mark trading pair as active
      (map-set active-trading-pairs standardized-pair-key true)
      
      ;; Record liquidity provider position
      (map-set liquidity-provider-positions 
        { provider-address: tx-sender, 
          primary-token: primary-token-contract, 
          secondary-token: secondary-token-contract }
        { owned-liquidity-shares: initial-liquidity-shares, 
          initial-deposit-height: stacks-block-height }
      )
      
      ;; Update global statistics
      (var-set total-active-pools (+ (var-get total-active-pools) u1))
      
      ;; Emit creation event
      (emit-liquidity-modification-event tx-sender 
                                        primary-token-contract 
                                        secondary-token-contract 
                                        primary-deposit-amount 
                                        secondary-deposit-amount 
                                        initial-liquidity-shares 
                                        "pool-creation")
      
      (ok initial-liquidity-shares)
    )
  )
)

;; Add liquidity to an existing trading pair pool
(define-public (contribute-additional-liquidity 
  (first-token <sip010-ft-trait>) 
  (second-token <sip010-ft-trait>) 
  (first-token-amount uint) 
  (second-token-amount uint) 
  (minimum-liquidity-shares uint))
  (let (
    (first-token-principal (contract-of first-token))
    (second-token-principal (contract-of second-token))
  )
    ;; Validation checks - BEFORE using principals in any operations
    (asserts! (not (var-get exchange-protocol-paused)) ERR-CONTRACT-TEMPORARILY-PAUSED)
    (asserts! (is-valid-contract first-token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (is-valid-contract second-token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (verify-token-whitelisted first-token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (asserts! (verify-token-whitelisted second-token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (asserts! (> first-token-amount u0) ERR-INVALID-SWAP-AMOUNT)
    (asserts! (> second-token-amount u0) ERR-INVALID-SWAP-AMOUNT)
    
    (let (
      (standardized-pair-key (create-standardized-pair-key first-token-principal second-token-principal))
      (primary-token-contract (get primary-token (create-standardized-pair-key first-token-principal second-token-principal)))
      (secondary-token-contract (get secondary-token (create-standardized-pair-key first-token-principal second-token-principal)))
      (is-first-token-primary (is-eq first-token-principal primary-token-contract))
      (primary-deposit-amount (if (is-eq first-token-principal primary-token-contract)
                                 first-token-amount 
                                 second-token-amount))
      (secondary-deposit-amount (if (is-eq first-token-principal primary-token-contract)
                                   second-token-amount 
                                   first-token-amount))
      (current-pool-state (unwrap! (map-get? trading-pair-pools standardized-pair-key) 
                                   ERR-LIQUIDITY-POOL-NOT-FOUND))
      (current-primary-reserves (get primary-token-reserves current-pool-state))
      (current-secondary-reserves (get secondary-token-reserves current-pool-state))
      (current-total-shares (get total-liquidity-shares current-pool-state))
      (calculated-liquidity-shares (calculate-liquidity-share-amount 
                                     primary-deposit-amount 
                                     secondary-deposit-amount 
                                     current-primary-reserves 
                                     current-secondary-reserves 
                                     current-total-shares))
      (current-provider-position (get owned-liquidity-shares 
                                     (get-liquidity-provider-position 
                                       tx-sender 
                                       primary-token-contract 
                                       secondary-token-contract)))
    )
      (asserts! (>= calculated-liquidity-shares minimum-liquidity-shares) 
                ERR-EXCESSIVE-PRICE-SLIPPAGE)
      
      ;; Execute token transfers
      (if is-first-token-primary
        (begin
          (try! (contract-call? first-token transfer 
                               primary-deposit-amount 
                               tx-sender 
                               (as-contract tx-sender) 
                               none))
          (try! (contract-call? second-token transfer 
                               secondary-deposit-amount 
                               tx-sender 
                               (as-contract tx-sender) 
                               none))
        )
        (begin
          (try! (contract-call? first-token transfer 
                               secondary-deposit-amount 
                               tx-sender 
                               (as-contract tx-sender) 
                               none))
          (try! (contract-call? second-token transfer 
                               primary-deposit-amount 
                               tx-sender 
                               (as-contract tx-sender) 
                               none))
        )
      )
      
      ;; Update pool reserves and shares
      (map-set trading-pair-pools standardized-pair-key {
        primary-token-reserves: (+ current-primary-reserves primary-deposit-amount),
        secondary-token-reserves: (+ current-secondary-reserves secondary-deposit-amount),
        total-liquidity-shares: (+ current-total-shares calculated-liquidity-shares),
        pool-creation-height: (get pool-creation-height current-pool-state),
        last-interaction-height: stacks-block-height
      })
      
      ;; Update provider position
      (map-set liquidity-provider-positions 
        { provider-address: tx-sender, 
          primary-token: primary-token-contract, 
          secondary-token: secondary-token-contract }
        { 
          owned-liquidity-shares: (+ current-provider-position calculated-liquidity-shares),
          initial-deposit-height: (get initial-deposit-height 
                                      (get-liquidity-provider-position 
                                        tx-sender 
                                        primary-token-contract 
                                        secondary-token-contract))
        }
      )
      
      ;; Emit liquidity addition event
      (emit-liquidity-modification-event tx-sender 
                                        primary-token-contract 
                                        secondary-token-contract 
                                        primary-deposit-amount 
                                        secondary-deposit-amount 
                                        calculated-liquidity-shares 
                                        "liquidity-add")
      
      (ok calculated-liquidity-shares)
    )
  )
)

;; Remove liquidity from a trading pair pool
(define-public (withdraw-provided-liquidity 
  (first-token <sip010-ft-trait>) 
  (second-token <sip010-ft-trait>) 
  (liquidity-shares-to-burn uint) 
  (minimum-first-token uint) 
  (minimum-second-token uint))
  (let (
    (first-token-principal (contract-of first-token))
    (second-token-principal (contract-of second-token))
  )
    ;; Validation checks - BEFORE using principals
    (asserts! (not (var-get exchange-protocol-paused)) ERR-CONTRACT-TEMPORARILY-PAUSED)
    (asserts! (is-valid-contract first-token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (is-valid-contract second-token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (verify-token-whitelisted first-token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (asserts! (verify-token-whitelisted second-token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (asserts! (> liquidity-shares-to-burn u0) ERR-INVALID-SWAP-AMOUNT)
    
    (let (
      (standardized-pair-key (create-standardized-pair-key first-token-principal second-token-principal))
      (primary-token-contract (get primary-token (create-standardized-pair-key first-token-principal second-token-principal)))
      (secondary-token-contract (get secondary-token (create-standardized-pair-key first-token-principal second-token-principal)))
      (current-pool-state (unwrap! (map-get? trading-pair-pools standardized-pair-key) 
                                   ERR-LIQUIDITY-POOL-NOT-FOUND))
      (current-primary-reserves (get primary-token-reserves current-pool-state))
      (current-secondary-reserves (get secondary-token-reserves current-pool-state))
      (current-total-shares (get total-liquidity-shares current-pool-state))
      (current-provider-position (get owned-liquidity-shares 
                                     (get-liquidity-provider-position 
                                       tx-sender 
                                       primary-token-contract 
                                       secondary-token-contract)))
      (primary-withdrawal-amount (/ (* liquidity-shares-to-burn current-primary-reserves) 
                                   current-total-shares))
      (secondary-withdrawal-amount (/ (* liquidity-shares-to-burn current-secondary-reserves) 
                                      current-total-shares))
      (is-first-token-primary (is-eq first-token-principal primary-token-contract))
      (first-token-withdrawal (if is-first-token-primary 
                                 primary-withdrawal-amount 
                                 secondary-withdrawal-amount))
      (second-token-withdrawal (if is-first-token-primary 
                                  secondary-withdrawal-amount 
                                  primary-withdrawal-amount))
    )
      (asserts! (>= current-provider-position liquidity-shares-to-burn) 
                ERR-INSUFFICIENT-TOKEN-BALANCE)
      (asserts! (>= first-token-withdrawal minimum-first-token) 
                ERR-EXCESSIVE-PRICE-SLIPPAGE)
      (asserts! (>= second-token-withdrawal minimum-second-token) 
                ERR-EXCESSIVE-PRICE-SLIPPAGE)
      (asserts! (> current-total-shares u0) ERR-ZERO-LIQUIDITY-PROVIDED)
      
      ;; Execute token transfers to provider
      (if is-first-token-primary
        (begin
          (try! (as-contract (contract-call? first-token transfer 
                                            primary-withdrawal-amount 
                                            tx-sender 
                                            tx-sender 
                                            none)))
          (try! (as-contract (contract-call? second-token transfer 
                                            secondary-withdrawal-amount 
                                            tx-sender 
                                            tx-sender 
                                            none)))
        )
        (begin
          (try! (as-contract (contract-call? first-token transfer 
                                            secondary-withdrawal-amount 
                                            tx-sender 
                                            tx-sender 
                                            none)))
          (try! (as-contract (contract-call? second-token transfer 
                                            primary-withdrawal-amount 
                                            tx-sender 
                                            tx-sender 
                                            none)))
        )
      )
      
      ;; Update pool state
      (map-set trading-pair-pools standardized-pair-key {
        primary-token-reserves: (- current-primary-reserves primary-withdrawal-amount),
        secondary-token-reserves: (- current-secondary-reserves secondary-withdrawal-amount),
        total-liquidity-shares: (- current-total-shares liquidity-shares-to-burn),
        pool-creation-height: (get pool-creation-height current-pool-state),
        last-interaction-height: stacks-block-height
      })
      
      ;; Update provider position
      (map-set liquidity-provider-positions 
        { provider-address: tx-sender, 
          primary-token: primary-token-contract, 
          secondary-token: secondary-token-contract }
        { 
          owned-liquidity-shares: (- current-provider-position liquidity-shares-to-burn),
          initial-deposit-height: (get initial-deposit-height 
                                      (get-liquidity-provider-position 
                                        tx-sender 
                                        primary-token-contract 
                                        secondary-token-contract))
        }
      )
      
      ;; Emit liquidity removal event
      (emit-liquidity-modification-event tx-sender 
                                        primary-token-contract 
                                        secondary-token-contract 
                                        primary-withdrawal-amount 
                                        secondary-withdrawal-amount 
                                        liquidity-shares-to-burn 
                                        "liquidity-remove")
      
      (ok { first-token-amount: first-token-withdrawal, 
            second-token-amount: second-token-withdrawal })
    )
  )
)

;; TOKEN SWAPPING FUNCTIONS - CORE TRADING FUNCTIONALITY
;; Execute a token swap using the constant product formula
(define-public (execute-token-swap 
  (input-token <sip010-ft-trait>) 
  (output-token <sip010-ft-trait>) 
  (input-amount uint) 
  (minimum-output-amount uint))
  (let (
    (input-token-principal (contract-of input-token))
    (output-token-principal (contract-of output-token))
  )
    ;; Comprehensive validation - BEFORE using principals
    (asserts! (not (var-get exchange-protocol-paused)) ERR-CONTRACT-TEMPORARILY-PAUSED)
    (asserts! (is-valid-contract input-token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (is-valid-contract output-token-principal) ERR-INVALID-TOKEN-CONTRACT)
    (asserts! (verify-token-whitelisted input-token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (asserts! (verify-token-whitelisted output-token-principal) ERR-TOKEN-NOT-WHITELISTED)
    (asserts! (not (is-eq input-token-principal output-token-principal)) ERR-IDENTICAL-TOKEN-ADDRESSES)
    (asserts! (> input-amount u0) ERR-INVALID-SWAP-AMOUNT)
    
    (let (
      (standardized-pair-key (create-standardized-pair-key input-token-principal output-token-principal))
      (current-pool-state (unwrap! (map-get? trading-pair-pools standardized-pair-key) 
                                   ERR-LIQUIDITY-POOL-NOT-FOUND))
      (is-input-token-primary (is-eq input-token-principal (get primary-token standardized-pair-key)))
      (input-reserve-amount (if (is-eq input-token-principal (get primary-token standardized-pair-key))
                              (get primary-token-reserves current-pool-state) 
                              (get secondary-token-reserves current-pool-state)))
      (output-reserve-amount (if (is-eq input-token-principal (get primary-token standardized-pair-key))
                               (get secondary-token-reserves current-pool-state) 
                               (get primary-token-reserves current-pool-state)))
      (calculated-output-amount (calculate-swap-output-amount 
                                  input-amount 
                                  input-reserve-amount 
                                  output-reserve-amount))
      (updated-input-reserves (+ input-reserve-amount input-amount))
      (updated-output-reserves (- output-reserve-amount calculated-output-amount))
      (protocol-fee-amount (/ (* input-amount TRADING-FEE-BASIS-POINTS) 
                             (* BASIS-POINTS-DENOMINATOR u10)))
    )
      (asserts! (>= calculated-output-amount minimum-output-amount) 
                ERR-EXCESSIVE-PRICE-SLIPPAGE)
      (asserts! (> output-reserve-amount calculated-output-amount) 
                ERR-INADEQUATE-POOL-LIQUIDITY)
      
      ;; Execute token transfers
      (try! (contract-call? input-token transfer 
                           input-amount 
                           tx-sender 
                           (as-contract tx-sender) 
                           none))
      (try! (as-contract (contract-call? output-token transfer 
                                        calculated-output-amount 
                                        tx-sender 
                                        tx-sender 
                                        none)))
      
      ;; Update pool reserves
      (map-set trading-pair-pools standardized-pair-key {
        primary-token-reserves: (if is-input-token-primary 
                                  updated-input-reserves 
                                  updated-output-reserves),
        secondary-token-reserves: (if is-input-token-primary 
                                    updated-output-reserves 
                                    updated-input-reserves),
        total-liquidity-shares: (get total-liquidity-shares current-pool-state),
        pool-creation-height: (get pool-creation-height current-pool-state),
        last-interaction-height: stacks-block-height
      })
      
      ;; Update protocol fee collection
      (map-set collected-protocol-fees input-token-principal 
        (+ (default-to u0 (map-get? collected-protocol-fees input-token-principal)) 
           protocol-fee-amount))
      (var-set accumulated-protocol-fees 
               (+ (var-get accumulated-protocol-fees) protocol-fee-amount))
      
      ;; Emit swap event
      (emit-token-swap-event tx-sender 
                            input-token-principal 
                            output-token-principal
                            input-amount 
                            calculated-output-amount)
      
      (ok calculated-output-amount)
    )
  )
)

;; CONTRACT INITIALIZATION - PROTOCOL SETUP
;; Initialize the exchange protocol with default settings
(define-public (initialize-exchange-protocol)
  (begin
    (asserts! (is-eq tx-sender CONTRACT-DEPLOYER) ERR-UNAUTHORIZED-ACCESS)
    ;; Initialize with common tokens (examples - replace with actual token contracts)
    ;; (try! (add-token-to-whitelist 'SP1H1733V5MZ3SZ9XRW9FKYGEZT0JDGEB8Y634C7R.wrapped-stx))
    ;; (try! (add-token-to-whitelist 'SP1H1733V5MZ3SZ9XRW9FKYGEZT0JDGEB8Y634C7R.usdc-token))
    (print { 
      event-type: "protocol-initialized", 
      deployer: CONTRACT-DEPLOYER, 
      height: stacks-block-height 
    })
    (ok true)
  )
)
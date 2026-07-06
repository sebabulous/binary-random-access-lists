open import Data.Nat
open import Data.Maybe
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; trans ; sym; subst)
open import Data.Nat.Properties
open import Data.Empty using (⊥ ; ⊥-elim)

open import Pow2
open import LazyCounter

-- firstTwoIncrement : {n : ℕ} → BC-Lazy n → BC-Lazy n
-- firstTwoIncrement end = end
-- firstTwoIncrement (step-1 bc) = step-1 (firstTwoIncrement bc)
-- firstTwoIncrement (step0 bc) = step0 (firstTwoIncrement bc)
-- firstTwoIncrement (step1 bc) = step1 (firstTwoIncrement bc)
-- firstTwoIncrement (step2 bc) = step0 (basicIncrement bc)

-- cost-BC-Lazy-basicDecrement : {n : ℕ} → {bc bc' : BC-Lazy n} → BC-Lazy-basicDecrement bc bc' → ℕ
-- cost-BC-Lazy-basicDecrement basdecr-end = 1
-- cost-BC-Lazy-basicDecrement (basdecr-step-1 f) = suc (cost-BC-Lazy-basicDecrement f)
-- cost-BC-Lazy-basicDecrement basdecr-step0 = 1
-- cost-BC-Lazy-basicDecrement basdecr-step1 = 1
-- cost-BC-Lazy-basicDecrement basdecr-step2 = 1

-- cost-BC-Lazy-firstBorrow : {n : ℕ} → {bc bc' : BC-Lazy n} → BC-Lazy-firstBorrow bc bc' → ℕ
-- cost-BC-Lazy-firstBorrow fb-end = 0
-- cost-BC-Lazy-firstBorrow (fb-step-1 f) = suc (cost-BC-Lazy-basicDecrement f)
-- cost-BC-Lazy-firstBorrow (fb-step0 f) = cost-BC-Lazy-firstBorrow f
-- cost-BC-Lazy-firstBorrow (fb-step1 f) = cost-BC-Lazy-firstBorrow f
-- cost-BC-Lazy-firstBorrow (fb-step2 f) = cost-BC-Lazy-firstBorrow f

-- cost-BC-Lazy-basicIncrement : {n : ℕ} → {bc bc' : BC-Lazy n} → BC-Lazy-basicIncrement bc bc' → ℕ
-- cost-BC-Lazy-basicIncrement basinc-end = 1
-- cost-BC-Lazy-basicIncrement basinc-step-1 = 1
-- cost-BC-Lazy-basicIncrement basinc-step0 = 1
-- cost-BC-Lazy-basicIncrement basinc-step1 = 1
-- cost-BC-Lazy-basicIncrement (basinc-step2 f) = suc (cost-BC-Lazy-basicIncrement f)

-- cost-BC-Lazy-firstTwoIncrement : {n : ℕ} → {bc bc' : BC-Lazy n} → BC-Lazy-firstTwoIncrement bc bc' → ℕ
-- cost-BC-Lazy-firstTwoIncrement inc-2-end = 0
-- cost-BC-Lazy-firstTwoIncrement (inc-2-step-1 f) = cost-BC-Lazy-firstTwoIncrement f
-- cost-BC-Lazy-firstTwoIncrement (inc-2-step0 f) = cost-BC-Lazy-firstTwoIncrement f
-- cost-BC-Lazy-firstTwoIncrement (inc-2-step1 f) = cost-BC-Lazy-firstTwoIncrement f
-- cost-BC-Lazy-firstTwoIncrement (inc-2-step2 f) = cost-BC-Lazy-basicIncrement f

-- cost-BC-Lazy-Step : {bc bc' : BC-Lazy 0} → BC-Lazy-Step bc bc' → ℕ
-- cost-BC-Lazy-Step inc-end = 1
-- cost-BC-Lazy-Step (inc-step-1 f) = suc (cost-BC-Lazy-firstTwoIncrement f)
-- cost-BC-Lazy-Step (inc-step0 f) = suc (cost-BC-Lazy-firstTwoIncrement f)
-- cost-BC-Lazy-Step (inc-step1 f) = suc (cost-BC-Lazy-basicIncrement f)
-- cost-BC-Lazy-Step (inc-step2 f) = suc (cost-BC-Lazy-basicIncrement f)
-- cost-BC-Lazy-Step decr-end = 1
-- cost-BC-Lazy-Step (decr-step-1 f) = suc (cost-BC-Lazy-basicDecrement f)
-- cost-BC-Lazy-Step (decr-step0 f) = suc (cost-BC-Lazy-basicDecrement f)
-- cost-BC-Lazy-Step (decr-step1 f) = suc (cost-BC-Lazy-firstBorrow f)
-- cost-BC-Lazy-Step (decr-step2 f) = suc (cost-BC-Lazy-firstBorrow f)

-- credit[_] : {n : ℕ} → (bc : BC-Lazy n) → ℕ
-- credit[ end ] = 0
-- credit[ step-1 bc ] = 2+ credit[ bc ]
-- credit[ step0 bc ] = credit[ bc ]
-- credit[ step1 bc ] = credit[ bc ]
-- credit[ step2 bc ] = 2+ credit[ bc ]


-- amortized-cost-BC-Lazy-Step : {bc bc' : BC-Lazy 0} → BC-Lazy-Step bc bc' → ℕ
-- amortized-cost-BC-Lazy-Step {bc} {bc'} f = cost-BC-Lazy-Step f + credit[ bc' ] ∸ credit[ bc ]

credit-basicIncrement : {n : ℕ} → (bc : BC-Lazy n) → credit[ basicIncrement bc ] ≤ 2+ credit[ bc ]
credit-basicIncrement end = z≤n
credit-basicIncrement (step-1 bc) = n≤m+n 4 credit[ basicIncrement (step-1 bc) ]
credit-basicIncrement (step0 bc) = n≤m+n 2 credit[ basicIncrement (step0 bc) ]
credit-basicIncrement (step1 bc) = n≤n credit[ basicIncrement (step1 bc) ]
credit-basicIncrement (step2 bc) = ≤-trans (credit-basicIncrement bc) (s≤s (s≤s (n≤m+n 2 credit[ bc ])))

credit-firstTwoIncrement : {n : ℕ} → (bc : BC-Lazy n) → credit[ firstTwoIncrement bc ] ≤ credit[ bc ]
credit-firstTwoIncrement end = z≤n
credit-firstTwoIncrement (step-1 bc) = s≤s (s≤s (credit-firstTwoIncrement bc))
credit-firstTwoIncrement (step0 bc) = credit-firstTwoIncrement bc
credit-firstTwoIncrement (step1 bc) = credit-firstTwoIncrement bc
credit-firstTwoIncrement (step2 bc) = credit-basicIncrement bc


lemma-8 : (m n : ℕ) → m ∸ suc n ≤ m ∸ n
lemma-8 zero n = z≤n
lemma-8 (suc m) zero = n≤m+n 1 m
lemma-8 (suc m) (suc n) = lemma-8 m n

amortized-cost-BC-Lazy-basicDecrement-bound : {n : ℕ} {bc : BC-Lazy n} → (bcStep : BC-Lazy-basicDecrement bc (basicDecrement bc)) → cost-BC-Lazy-basicDecrement bcStep + credit[ basicDecrement bc ] ∸ suc credit[ bc ] ≤ 2
amortized-cost-BC-Lazy-basicDecrement-bound {n} {end} basdecr-end = s≤s (s≤s z≤n)
amortized-cost-BC-Lazy-basicDecrement-bound {n} {step-1 bc} (basdecr-step-1 bcStep) =
  begin
    cost-BC-Lazy-basicDecrement bcStep + credit[ basicDecrement bc ] ∸ 2+ credit[ bc ]
  ≡⟨ cong (cost-BC-Lazy-basicDecrement bcStep + credit[ basicDecrement bc ] ∸_) (+-comm 1 (suc credit[ bc ])) ⟩
    cost-BC-Lazy-basicDecrement bcStep + credit[ basicDecrement bc ] ∸ (suc credit[ bc ] + 1)
  ≡⟨ sym (∸-+-assoc (cost-BC-Lazy-basicDecrement bcStep + credit[ basicDecrement bc ]) (suc credit[ bc ]) 1) ⟩
    cost-BC-Lazy-basicDecrement bcStep + credit[ basicDecrement bc ] ∸ suc credit[ bc ] ∸ 1
  ≡⟨⟩
    (cost-BC-Lazy-basicDecrement bcStep + credit[ basicDecrement bc ] ∸ suc credit[ bc ]) ∸ 1
  ≤⟨ helper (cost-BC-Lazy-basicDecrement bcStep + credit[ basicDecrement bc ] ∸ suc credit[ bc ]) (amortized-cost-BC-Lazy-basicDecrement-bound {suc n} {bc} bcStep) ⟩
    2
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper : (m' : ℕ) → m' ≤ 2 → m' ∸ 1 ≤ 2
    helper zero H = H
    helper (suc zero) H = z≤n
    helper (2+ zero) H = s≤s z≤n
    helper (2+ (suc m')) (s≤s (s≤s ()))
amortized-cost-BC-Lazy-basicDecrement-bound {n} {step0 bc} basdecr-step0 rewrite +-∸-assoc 2 {credit[ bc ]} {credit[ bc ]} (n≤n credit[ bc ]) rewrite n∸n≡0 credit[ bc ] = s≤s (s≤s z≤n)
amortized-cost-BC-Lazy-basicDecrement-bound {n} {step1 bc} basdecr-step1 rewrite n∸n≡0 credit[ bc ] = z≤n
amortized-cost-BC-Lazy-basicDecrement-bound {n} {step2 bc} basdecr-step2 rewrite m≤n⇒m∸n≡0 {credit[ bc ]} {2+ credit[ bc ]} (n≤m+n 2 credit[ bc ]) = z≤n

amortized-cost-BC-Lazy-basicIncrement : {n : ℕ} {bc : BC-Lazy n} → (bcStep : BC-Lazy-basicIncrement bc (basicIncrement bc)) → cost-BC-Lazy-basicIncrement bcStep + credit[ basicIncrement bc ] ∸ 2+ (suc credit[ bc ]) ≡ 0
amortized-cost-BC-Lazy-basicIncrement {n} basinc-end = refl
amortized-cost-BC-Lazy-basicIncrement {n} {step-1 bc} basinc-step-1 =
  begin
    cost-BC-Lazy-basicIncrement (basinc-step-1 {_} {bc}) + credit[ basicIncrement (step-1 bc) ] ∸ 2+ (suc credit[ step-1 bc ])
  ≡⟨ m≤n⇒m∸n≡0 {credit[ bc ]} {2+ (2+ (credit[ bc ]))} (n≤m+n 4 credit[ bc ]) ⟩
    0
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
amortized-cost-BC-Lazy-basicIncrement {n} {step0 bc} basinc-step0 =
  begin
    cost-BC-Lazy-basicIncrement (basinc-step0 {_} {bc}) + credit[ basicIncrement (step0 bc) ] ∸ 2+ (suc credit[ step0 bc ])
  ≡⟨ m≤n⇒m∸n≡0 {credit[ bc ]} {2+ credit[ bc ]} (n≤m+n 2 credit[ bc ]) ⟩
    0
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
amortized-cost-BC-Lazy-basicIncrement {n} {step1 bc} basinc-step1 =
  begin
    cost-BC-Lazy-basicIncrement (basinc-step1 {_} {bc}) + credit[ basicIncrement (step1 bc) ] ∸ 2+ (suc credit[ step1 bc ])
  ≡⟨ n∸n≡0 credit[ bc ] ⟩
    0
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
amortized-cost-BC-Lazy-basicIncrement {n} {step2 bc} (basinc-step2 bcStep) =
  begin
    cost-BC-Lazy-basicIncrement (basinc-step2 bcStep) + credit[ basicIncrement (step2 bc) ] ∸ 2+ (suc credit[ step2 bc ])
  ≡⟨ helper {cost-BC-Lazy-basicIncrement bcStep + credit[ basicIncrement bc ]} {2+ (suc credit[ bc ])} (amortized-cost-BC-Lazy-basicIncrement {suc n} {bc} bcStep) ⟩
    0
  ∎
  where
    open Relation.Binary.PropositionalEquality.≡-Reasoning

    helper : {m' n' : ℕ} → m' ∸ n' ≡ 0 → m' ∸ suc n' ≡ 0
    helper {zero} {zero} H = H
    helper {zero} {suc n'} H = H
    helper {suc m'} {suc n'} H = helper {m'} {n'} H

amortized-cost-BC-Lazy-firstTwoIncrement-bound' : {n : ℕ} {bc : BC-Lazy n} → (bcStep : BC-Lazy-firstTwoIncrement bc (firstTwoIncrement bc)) → suc (cost-BC-Lazy-firstTwoIncrement bcStep) + credit[ firstTwoIncrement bc ] ∸ credit[ bc ] ≤ 4
amortized-cost-BC-Lazy-firstTwoIncrement-bound' {n} {end} inc-2-end = s≤s z≤n
amortized-cost-BC-Lazy-firstTwoIncrement-bound' {n} {step-1 bc} (inc-2-step-1 bcStep) =
  begin
    suc (cost-BC-Lazy-firstTwoIncrement (inc-2-step-1 bcStep)) + credit[ firstTwoIncrement (step-1 bc) ] ∸ credit[ step-1 bc ]
  ≡⟨⟩
    cost-BC-Lazy-firstTwoIncrement bcStep + 2+ credit[ firstTwoIncrement bc ] ∸ suc credit[ bc ]
  ≡⟨ cong (_∸ suc credit[ bc ]) (+-suc (cost-BC-Lazy-firstTwoIncrement bcStep) (suc credit[ firstTwoIncrement bc ])) ⟩
    suc (cost-BC-Lazy-firstTwoIncrement bcStep) + suc credit[ firstTwoIncrement bc ] ∸ suc credit[ bc ]
  ≡⟨ cong (_∸ suc credit[ bc ]) (+-suc (suc (cost-BC-Lazy-firstTwoIncrement bcStep)) credit[ firstTwoIncrement bc ]) ⟩
    2+ (cost-BC-Lazy-firstTwoIncrement bcStep) + credit[ firstTwoIncrement bc ] ∸ suc credit[ bc ]
  ≤⟨ amortized-cost-BC-Lazy-firstTwoIncrement-bound' bcStep ⟩
    4
  ∎
  where open Data.Nat.Properties.≤-Reasoning
amortized-cost-BC-Lazy-firstTwoIncrement-bound' {n} {step0 bc} (inc-2-step0 bcStep) = amortized-cost-BC-Lazy-firstTwoIncrement-bound' bcStep
amortized-cost-BC-Lazy-firstTwoIncrement-bound' {n} {step1 bc} (inc-2-step1 bcStep) = amortized-cost-BC-Lazy-firstTwoIncrement-bound' bcStep
amortized-cost-BC-Lazy-firstTwoIncrement-bound' {n} {step2 bc} (inc-2-step2 x) =
  begin
    suc (cost-BC-Lazy-firstTwoIncrement (inc-2-step2 x)) + credit[ firstTwoIncrement (step2 bc) ] ∸ credit[ step2 bc ]
  ≡⟨⟩
    cost-BC-Lazy-basicIncrement x + credit[ basicIncrement bc ] ∸ suc credit[ bc ]
  ≤⟨ helper {cost-BC-Lazy-basicIncrement x + credit[ basicIncrement bc ]} {suc credit[ bc ]} (amortized-cost-BC-Lazy-basicIncrement {suc n} {bc} x) ⟩
    2
  ≤⟨ s≤s (s≤s z≤n) ⟩
    4
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper' : {m' : ℕ} → m' ∸ 1 ≡ 0 → suc m' ≤ 2
    helper' {zero} H = s≤s z≤n
    helper' {suc zero} H = s≤s (s≤s z≤n)

    helper : {m' n' : ℕ} → m' ∸ 2+ n' ≡ 0 → m' ∸ n' ≤ 2
    helper {zero} {zero} H = z≤n
    helper {zero} {suc n'} H = z≤n
    helper {suc m'} {zero} H = helper' {m'} H
    helper {suc m'} {suc n'} H = helper {m'} {n'} H


amortized-cost-BC-Lazy-firstTwoIncrement-bound : {n : ℕ} {bc : BC-Lazy n} → (bcStep : BC-Lazy-firstTwoIncrement bc (firstTwoIncrement bc)) → cost-BC-Lazy-firstTwoIncrement bcStep + credit[ firstTwoIncrement bc ] ∸ suc credit[ bc ] ≤ 4
amortized-cost-BC-Lazy-firstTwoIncrement-bound {n} {end} inc-2-end = z≤n
amortized-cost-BC-Lazy-firstTwoIncrement-bound {n} {step-1 bc} (inc-2-step-1 bcStep) =
  begin
    cost-BC-Lazy-firstTwoIncrement (inc-2-step-1 bcStep) + credit[ firstTwoIncrement (step-1 bc) ] ∸ suc credit[ step-1 bc ]
  ≡⟨⟩
    cost-BC-Lazy-firstTwoIncrement bcStep + credit[ step-1 (firstTwoIncrement bc) ] ∸ suc (2+ credit[ bc ])
  ≡⟨⟩
    cost-BC-Lazy-firstTwoIncrement bcStep + 2+ credit[ firstTwoIncrement bc ] ∸ suc (2+ credit[ bc ])
  ≡⟨ cong (_∸ suc (2+ credit[ bc ])) (+-suc (cost-BC-Lazy-firstTwoIncrement bcStep) (suc credit[ firstTwoIncrement bc ])) ⟩
    suc (cost-BC-Lazy-firstTwoIncrement bcStep) + suc credit[ firstTwoIncrement bc ] ∸ suc (2+ credit[ bc ])
  ≡⟨ cong (_∸ suc (2+ credit[ bc ])) (+-suc (suc (cost-BC-Lazy-firstTwoIncrement bcStep)) (credit[ firstTwoIncrement bc ])) ⟩
    cost-BC-Lazy-firstTwoIncrement bcStep + credit[ firstTwoIncrement bc ] ∸ suc credit[ bc ]
  ≤⟨ amortized-cost-BC-Lazy-firstTwoIncrement-bound {suc n} {bc} bcStep ⟩
    4
  ∎
  where open Data.Nat.Properties.≤-Reasoning
amortized-cost-BC-Lazy-firstTwoIncrement-bound {n} {step0 bc} (inc-2-step0 bcStep) = amortized-cost-BC-Lazy-firstTwoIncrement-bound bcStep
amortized-cost-BC-Lazy-firstTwoIncrement-bound {n} {step1 bc} (inc-2-step1 bcStep) = amortized-cost-BC-Lazy-firstTwoIncrement-bound bcStep
amortized-cost-BC-Lazy-firstTwoIncrement-bound {n} {step2 bc} (inc-2-step2 x) =
  begin
    cost-BC-Lazy-firstTwoIncrement (inc-2-step2 x) + credit[ firstTwoIncrement (step2 bc) ] ∸ suc credit[ step2 bc ]
  ≡⟨⟩
    cost-BC-Lazy-basicIncrement x + credit[ basicIncrement bc ] ∸ 2+ (suc credit[ bc ])
  ≡⟨ amortized-cost-BC-Lazy-basicIncrement {suc n} {bc} x ⟩
    0
  -- ≤⟨ amortized-cost-BC-Lazy-basicIncrement {suc n} {bc} x ⟩
  --   2
  ≤⟨ z≤n ⟩
    4
  ∎
  where open Data.Nat.Properties.≤-Reasoning

amortized-cost-BC-Lazy-firstBorrow-bound : {n : ℕ} → {bc : BC-Lazy n} → (bcStep : BC-Lazy-firstBorrow bc (firstBorrow bc)) → cost-BC-Lazy-firstBorrow bcStep + credit[ firstBorrow bc ] ∸ credit[ bc ] ≤ 2
amortized-cost-BC-Lazy-firstBorrow-bound {n} {end} fb-end = z≤n
amortized-cost-BC-Lazy-firstBorrow-bound {n} {step-1 bc} (fb-step-1 x) = amortized-cost-BC-Lazy-basicDecrement-bound {suc n} {bc} x
amortized-cost-BC-Lazy-firstBorrow-bound {n} {step0 bc} (fb-step0 bcStep) = amortized-cost-BC-Lazy-firstBorrow-bound bcStep
amortized-cost-BC-Lazy-firstBorrow-bound {n} {step1 bc} (fb-step1 bcStep) = amortized-cost-BC-Lazy-firstBorrow-bound bcStep
amortized-cost-BC-Lazy-firstBorrow-bound {n} {step2 bc} (fb-step2 bcStep) = helper (cost-BC-Lazy-firstBorrow bcStep) credit[ firstBorrow bc ] credit[ bc ] (amortized-cost-BC-Lazy-firstBorrow-bound {suc n} {bc} bcStep)
-- amortized-cost-BC-Lazy-firstBorrow-bound {n} {step2 bc} (fb-step2 bcStep) = {!   !}
  where
    helper : (m' n' k' : ℕ) → m' + n' ∸ k' ≤ 2 → m' + 2+ n' ∸ 2+ k' ≤ 2
    helper zero zero zero H = H
    helper zero zero (suc k') H = H
    helper zero (suc n') zero H = H
    helper zero (suc n') (suc k') H = H
    helper (suc m') zero zero H =
      begin
        m' + 2 ∸ 1
      ≡⟨ cong (_∸ 1) (+-suc m' 1) ⟩
        m' + 1
      ≡⟨ +-suc m' 0 ⟩
        suc (m' + 0)
      ≤⟨ H ⟩
        2
      ∎
      where open Data.Nat.Properties.≤-Reasoning
    helper (suc m') zero (suc k') H = helper m' 0 k' H
    helper (suc m') (suc n') zero H =
      begin
        m' + 2+ (suc n') ∸ 1
      ≡⟨ cong (_∸ 1) (+-suc m' (2+ n')) ⟩
        m' + 2+ n'
      ≡⟨ +-suc m' (suc n') ⟩
        suc m' + suc n'
      ≤⟨ H ⟩
        2
      ∎
      where open Data.Nat.Properties.≤-Reasoning
    helper (suc m') (suc n') (suc k') H = helper m' (suc n') k' H

amortized-cost-BC-Lazy-Step-bound : {bc bc' : BC-Lazy 0} → (bcStep : BC-Lazy-Step bc bc') → amortized-cost-BC-Lazy-Step bcStep ≤ 4
amortized-cost-BC-Lazy-Step-bound {end} {step-1 bc'} decr-end = s≤s (s≤s (s≤s z≤n))
amortized-cost-BC-Lazy-Step-bound {end} {step1 bc'} inc-end = s≤s z≤n
amortized-cost-BC-Lazy-Step-bound {step-1 bc} {step0 bc'} (inc-step-1 x) =
  begin
    amortized-cost-BC-Lazy-Step (inc-step-1 x)
  ≡⟨⟩
    cost-BC-Lazy-Step (inc-step-1 x) + credit[ step0 bc' ] ∸ credit[ step-1 bc ]
  ≡⟨⟩
    suc (cost-BC-Lazy-firstTwoIncrement x) + credit[ bc' ] ∸ 2+ credit[ bc ]
  ≡⟨⟩
    cost-BC-Lazy-firstTwoIncrement x + credit[ bc' ] ∸ suc credit[ bc ]
  ≤⟨ amortized-cost-BC-Lazy-firstTwoIncrement-bound {1} {bc} x ⟩
    4
  ∎
  where open Data.Nat.Properties.≤-Reasoning
amortized-cost-BC-Lazy-Step-bound {step-1 bc} {_} (decr-step-1 x) =
  begin
    amortized-cost-BC-Lazy-Step (decr-step-1 x)
  ≡⟨⟩
    cost-BC-Lazy-Step (decr-step-1 x) + credit[ step0 (basicDecrement bc) ] ∸ credit[ step-1 bc ]
  ≡⟨⟩
    suc (cost-BC-Lazy-basicDecrement x) + credit[ basicDecrement bc ] ∸ 2+ credit[ bc ]
  ≡⟨⟩
    cost-BC-Lazy-basicDecrement x + credit[ basicDecrement bc ] ∸ suc credit[ bc ]
  ≤⟨ amortized-cost-BC-Lazy-basicDecrement-bound {1} {bc} x ⟩
    2
  ≤⟨ s≤s (s≤s z≤n) ⟩
    4
  ∎
  where open Data.Nat.Properties.≤-Reasoning
amortized-cost-BC-Lazy-Step-bound {step0 bc} {_} (inc-step0 x) =
  begin
    amortized-cost-BC-Lazy-Step (inc-step0 x)
  ≡⟨⟩
    cost-BC-Lazy-Step (inc-step0 x) + credit[ step1 (firstTwoIncrement bc) ] ∸ credit[ step0 bc ]
  ≡⟨⟩
    suc (cost-BC-Lazy-firstTwoIncrement x) + credit[ firstTwoIncrement bc ] ∸ credit[ bc ]
  ≤⟨ amortized-cost-BC-Lazy-firstTwoIncrement-bound' {1} {bc} x ⟩
    4
  ∎
  where open Data.Nat.Properties.≤-Reasoning
amortized-cost-BC-Lazy-Step-bound {step0 bc} {step1 bc'} (decr-step0 x) =
  begin
    amortized-cost-BC-Lazy-Step (decr-step0 x)
  ≡⟨⟩
    suc (cost-BC-Lazy-basicDecrement x) + credit[ basicDecrement bc ] ∸ credit[ bc ]
  ≤⟨ helper (cost-BC-Lazy-basicDecrement x + credit[ basicDecrement bc ]) credit[ bc ] (amortized-cost-BC-Lazy-basicDecrement-bound {1} {bc} x) ⟩
    4
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper : (m' n' : ℕ) → m' ∸ suc n' ≤ 2 → suc m' ∸ n' ≤ 4
    helper zero zero H = s≤s z≤n
    helper zero (suc n') H rewrite 0∸n≡0 n' = z≤n
    helper (suc m') zero H = s≤s (s≤s H)
    helper (suc m') (suc n') H = helper m' n' H
amortized-cost-BC-Lazy-Step-bound {step1 bc} {step0 bc'} (inc-step1 x) =
  begin
    amortized-cost-BC-Lazy-Step (inc-step1 x)
  ≡⟨⟩
    cost-BC-Lazy-Step (inc-step1 x) + credit[ basicIncrement bc ] ∸ credit[ step1 bc ]
  ≡⟨⟩
    suc (cost-BC-Lazy-basicIncrement x) + credit[ basicIncrement bc ] ∸ credit[ bc ]
  ≤⟨ helper (cost-BC-Lazy-basicIncrement x + credit[ basicIncrement bc ]) (credit[ bc ]) (amortized-cost-BC-Lazy-basicIncrement {1} {bc} x) ⟩
    4
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper' : (m' : ℕ) → m' ∸ 2 ≡ 0 → 2+ m' ≤ 4
    helper' zero H = s≤s (s≤s z≤n)
    helper' (suc zero) H = s≤s (s≤s (s≤s z≤n))
    helper' (2+ zero) H = s≤s (s≤s (s≤s (s≤s z≤n)))

    helper : (m' n' : ℕ) → m' ∸ 2+ (suc n') ≡ 0 → suc m' ∸ n' ≤ 4
    helper zero zero H = s≤s z≤n
    helper zero (suc n') H rewrite 0∸n≡0 n' = z≤n
    helper (suc m') zero H = helper' m' H
    helper (suc m') (suc n') H = helper m' n' H
amortized-cost-BC-Lazy-Step-bound {step1 bc} {_} (decr-step1 x) =
  begin
    amortized-cost-BC-Lazy-Step (decr-step1 x)
  ≡⟨⟩
    suc (cost-BC-Lazy-firstBorrow x) + credit[ firstBorrow bc ] ∸ credit[ bc ]
  ≤⟨ helper (cost-BC-Lazy-firstBorrow x + credit[ firstBorrow bc ]) credit[ bc ] (amortized-cost-BC-Lazy-firstBorrow-bound {1} {bc} x) ⟩
    4
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper : (m' n' : ℕ) → m' ∸ n' ≤ 2 → suc m' ∸ n' ≤ 4
    helper zero zero H = s≤s z≤n
    helper zero (suc n') H rewrite 0∸n≡0 n' = z≤n
    helper (suc zero) zero (s≤s H) = s≤s (s≤s z≤n)
    helper (2+ zero) zero (s≤s (s≤s H)) = s≤s (s≤s (s≤s z≤n))
    helper (2+ (suc m')) zero (s≤s (s≤s ()))
    helper (suc m') (suc n') H = helper m' n' H
amortized-cost-BC-Lazy-Step-bound {step2 bc} {step1 bc'} (inc-step2 x) =
  begin
    amortized-cost-BC-Lazy-Step (inc-step2 x)
  ≡⟨⟩
    cost-BC-Lazy-Step (inc-step2 x) + credit[ step1 (basicIncrement bc) ] ∸ credit[ step2 bc ]
  ≡⟨⟩
    suc (cost-BC-Lazy-basicIncrement x) + credit[ basicIncrement bc ] ∸ 2+ credit[ bc ]
  ≡⟨⟩
    cost-BC-Lazy-basicIncrement x + credit[ basicIncrement bc ] ∸ suc credit[ bc ]
  ≤⟨ helper (cost-BC-Lazy-basicIncrement x + credit[ basicIncrement bc ]) (suc credit[ bc ]) (amortized-cost-BC-Lazy-basicIncrement {1} {bc} x) ⟩
    4
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper : (m' n' : ℕ) → m' ∸ (2+ n') ≡ 0 → suc m' ∸ (suc n') ≤ 4
    helper zero zero H = z≤n
    helper zero (suc n') H = z≤n
    helper (suc zero) zero H = s≤s z≤n
    helper (2+ zero) zero H = s≤s (s≤s z≤n)
    helper (suc m') (suc n') H = helper m' n' H
amortized-cost-BC-Lazy-Step-bound {step2 bc} {_} (decr-step2 x) =
  begin
    amortized-cost-BC-Lazy-Step (decr-step2 x)
  ≡⟨⟩
    cost-BC-Lazy-firstBorrow x + credit[ firstBorrow bc ] ∸ suc credit[ bc ]
  ≤⟨ helper (cost-BC-Lazy-firstBorrow x + credit[ firstBorrow bc ]) credit[ bc ] (amortized-cost-BC-Lazy-firstBorrow-bound {1} {bc} x) ⟩
    4
  ∎
  where
    open Data.Nat.Properties.≤-Reasoning

    helper : (m' n' : ℕ) → m' ∸ n' ≤ 2 → m' ∸ (suc n') ≤ 4
    helper zero zero H = z≤n
    helper zero (suc n') H = z≤n
    helper (suc zero) zero H = z≤n
    helper (2+ zero) zero H = s≤s z≤n
    helper (2+ (suc m')) zero (s≤s (s≤s ()))
    helper (suc m') (suc n') H = helper m' n' H
  
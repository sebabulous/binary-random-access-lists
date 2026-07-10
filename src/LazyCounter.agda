open import Data.Nat
open import Data.Maybe
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; trans ; sym; subst)
open import Data.Nat.Properties
open import Data.Empty using (⊥ ; ⊥-elim)

open import Helpers



-- 
-- The doubly lazy binary counter is an alternative implementation for
-- a counter. While the implementation is more complex, its (amortized)
-- computational complexity is better that that of the 'regular'
-- binary counter.
-- 
-- NOTE: In the corresponding lecture notes, counter-states where the
-- least-significant bit is either -1 or 2 are not reachable. However,
-- for completeness, we do allow such states. We provide proofs of
-- correctness of our implementation.
-- 
-- OVERVIEW:
-- * Definition of a lazy counter
-- * Increment/ decrement functions
-- * Helper lemmas
-- * Correctness proofs of increment/ decrement functions
-- 
-- See `LazyCounterBound.agda` for the actual proof of bound amortized
-- complexity.
-- 


data BC-Lazy : ℕ → Set where
  end : {n : ℕ} → BC-Lazy n
  step-1 : {n : ℕ} → BC-Lazy (suc n) → BC-Lazy n
  step0 : {n : ℕ} → BC-Lazy (suc n) → BC-Lazy n
  step1 : {n : ℕ} → BC-Lazy (suc n) → BC-Lazy n
  step2 : {n : ℕ} → BC-Lazy (suc n) → BC-Lazy n




--
-- Conversion to ℕ
-- 
-- This function uses an accumulator for the positive (accP) and negative (accN) part of the counter.
-- When the end is reached, we simply subtract the negative part from the positive part.
-- It follows that the ℕ-representation of the counter is positive only if accN ≤ accP.
--
BC-Lazy-to-Nat-helper : {n : ℕ} → (accN accP : ℕ) → BC-Lazy n → ℕ
BC-Lazy-to-Nat-helper {n} accN accP end = accP ∸ accN
BC-Lazy-to-Nat-helper {n} accN accP (step-1 bc') = BC-Lazy-to-Nat-helper (accN + 2^ n) accP bc'
BC-Lazy-to-Nat-helper {n} accN accP (step0 bc') = BC-Lazy-to-Nat-helper accN accP bc'
BC-Lazy-to-Nat-helper {n} accN accP (step1 bc') = BC-Lazy-to-Nat-helper accN (accP + 2^ n) bc'
BC-Lazy-to-Nat-helper {n} accN accP (step2 bc') = BC-Lazy-to-Nat-helper accN (accP + 2^ (suc n)) bc'

BC-Lazy-to-Nat : {m : ℕ} → BC-Lazy m → ℕ
BC-Lazy-to-Nat bc = BC-Lazy-to-Nat-helper 0 0 bc





--
-- Non-negative counters. `NonNeg-BC-Lazy` enforces that
-- the ℕ-representation is greater than or equal to 0
--

data NonNeg-BC-Lazy {n : ℕ} (accN : ℕ) (accP : ℕ) : BC-Lazy n → Set where
  NN-end : accN ≤ accP → NonNeg-BC-Lazy {n} accN accP end
  NN-step-1 : {bc : BC-Lazy (suc n)} → NonNeg-BC-Lazy {suc n} (2^ n + accN) accP bc → NonNeg-BC-Lazy {n} accN accP (step-1 bc)
  NN-step0 : {bc : BC-Lazy (suc n)} → NonNeg-BC-Lazy {suc n} accN accP bc → NonNeg-BC-Lazy {n} accN accP (step0 bc)
  NN-step1 : {bc : BC-Lazy (suc n)} → NonNeg-BC-Lazy {suc n} accN (2^ n + accP) bc → NonNeg-BC-Lazy {n} accN accP (step1 bc)
  NN-step2 : {bc : BC-Lazy (suc n)} → NonNeg-BC-Lazy {suc n} accN (2^ (suc n) + accP) bc → NonNeg-BC-Lazy {n} accN accP (step2 bc)



--
-- INCREMENT/ DECREMENT
-- 
-- We define three increment functions:
-- * lazyIncrement/ lazyDecrement: This is the main function being called. In a practical implementation,
--   this would be the only function exposed to the user
-- * firstTwoIncrement/ firstBorrow: This helper function scans for the first `2`/ `-1` in the counter and carries/ 'borrows' it.
-- * basicIncrement/ basicDecrement: This helper function behaves like a regular binary increment/ decrement, differing in 
-- that it increments to '2' before a carry is executed.
--

-- 
-- Increment the first digit, carrying if the current digit is a 2. `basicIncrement`
-- should increment the ℕ-representation of the counter by 2^ n (where n is the index of the current bit).
-- 
-- CORRECTNESS: `basicIncrement-correct`
basicIncrement : {n : ℕ} → (bc : BC-Lazy n) → BC-Lazy n
basicIncrement end = step1 end
basicIncrement (step-1 bc) = step0 bc
basicIncrement (step0 bc) = step1 bc
basicIncrement (step1 bc) = step2 bc
basicIncrement (step2 bc) = step1 (basicIncrement bc)

-- Scan the binary number and carry the first 2. `firstTwoIncrement` does
-- NOT change the value of the counter.
-- 
-- CORRECTNESS: firstTwoIncrement-correct
firstTwoIncrement : {n : ℕ} → BC-Lazy n → BC-Lazy n
firstTwoIncrement end = end
firstTwoIncrement (step-1 bc) = step-1 (firstTwoIncrement bc)
firstTwoIncrement (step0 bc) = step0 (firstTwoIncrement bc)
firstTwoIncrement (step1 bc) = step1 (firstTwoIncrement bc)
firstTwoIncrement (step2 bc) = step0 (basicIncrement bc)

-- Increment the counter by 1, note that this function can only be called
-- on a 'complete' counter (i.e. the current bit-index is 0). The ℕ representation
-- of the counter should increment by 1.
lazyIncrement : BC-Lazy 0 → BC-Lazy 0
lazyIncrement end = step1 end
lazyIncrement (step-1 bc) = step0 (firstTwoIncrement bc)
lazyIncrement (step0 bc) = step1 (firstTwoIncrement bc)
lazyIncrement (step1 bc) = step0 (basicIncrement bc)
lazyIncrement (step2 bc) = step1 (basicIncrement bc)


basicDecrement : {n : ℕ} → BC-Lazy n → BC-Lazy n
basicDecrement end = step-1 end
basicDecrement (step-1 bc) = step0 (basicDecrement bc)
basicDecrement (step0 bc) = step-1 bc
basicDecrement (step1 bc) = step0 bc
basicDecrement (step2 bc) = step1 bc

firstBorrow : {n : ℕ} → (bc : BC-Lazy n) → BC-Lazy n
firstBorrow end = end
firstBorrow (step-1 bc) = step1 (basicDecrement bc)
firstBorrow (step0 bc) = step0 (firstBorrow bc)
firstBorrow (step1 bc) = step1 (firstBorrow bc)
firstBorrow (step2 bc) = step2 (firstBorrow bc)

lazyDecrement : (bc : BC-Lazy 0) → BC-Lazy 0
lazyDecrement end = step-1 end
lazyDecrement (step-1 bc) = step0 (basicDecrement bc)
lazyDecrement (step0 bc) = step1 (basicDecrement bc)
lazyDecrement (step1 bc) = step0 (firstBorrow bc)
lazyDecrement (step2 bc) = step1 (firstBorrow bc)










--
-- Next follow a set of helper lemmas. These mostly target the accumulators
-- of `BC-Lazy-to-Nat-helper`, NonNeg-BC-Lazy and NonZero-BC-Lazy.
--

BC-Lazy-to-Nat-helper-accP : {m n accN accP : ℕ} {bc : BC-Lazy n} → (nnBC : NonNeg-BC-Lazy {n} accN accP bc) → m + BC-Lazy-to-Nat-helper accN accP bc ≡ BC-Lazy-to-Nat-helper accN (m + accP) bc
BC-Lazy-to-Nat-helper-accP {m} {n} {accN} {accP} {end} (NN-end x) = sym (+-∸-assoc m {accP} {accN} x)
BC-Lazy-to-Nat-helper-accP {m} {n} {accN} {accP} {step-1 bc} (NN-step-1 nnBC) = BC-Lazy-to-Nat-helper-accP {m} {suc n} {accN + 2^ n} {accP} {bc} (subst (λ z → NonNeg-BC-Lazy z accP bc) (+-comm (2^ n) accN) nnBC)
BC-Lazy-to-Nat-helper-accP {m} {n} {accN} {accP} {step0 bc} (NN-step0 nnBC) = BC-Lazy-to-Nat-helper-accP nnBC
BC-Lazy-to-Nat-helper-accP {m} {n} {accN} {accP} {step1 bc} (NN-step1 nnBC) =
  begin
    m + BC-Lazy-to-Nat-helper accN accP (step1 bc)
  ≡⟨⟩
    m + BC-Lazy-to-Nat-helper accN (accP + 2^ n) bc
  ≡⟨ BC-Lazy-to-Nat-helper-accP {m} {suc n} {accN} {accP + 2^ n} {bc} (subst (λ z → NonNeg-BC-Lazy accN z bc) (+-comm (2^ n) accP) nnBC) ⟩
    BC-Lazy-to-Nat-helper accN (m + (accP + 2^ n)) bc
  ≡⟨ subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (m + accP + (2^ n)) bc) (+-assoc m accP (2^ n)) refl ⟩
    BC-Lazy-to-Nat-helper accN (m + accP + 2^ n) bc
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN (m + accP) (step1 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
BC-Lazy-to-Nat-helper-accP {m} {n} {accN} {accP} {step2 bc} (NN-step2 nnBC) =
  begin
    m + BC-Lazy-to-Nat-helper accN accP (step2 bc)
  ≡⟨ subst (λ z → m + BC-Lazy-to-Nat-helper accN z bc ≡ m + BC-Lazy-to-Nat-helper accN ((2^ n) + ((2^ n) + zero) + accP) bc) (+-comm ((2^ n) + ((2^ n) + zero)) accP) refl ⟩
    m + BC-Lazy-to-Nat-helper accN (2^ (suc n) + accP) bc
  ≡⟨ BC-Lazy-to-Nat-helper-accP {m} {suc n} {accN} {2^ (suc n) + accP} {bc} nnBC ⟩
    BC-Lazy-to-Nat-helper accN (m + (2^ (suc n) + accP)) bc
  ≡⟨ subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (2^ suc n + (m + accP)) bc) (sym (swap-assoc m (2^ suc n) accP)) refl ⟩
    BC-Lazy-to-Nat-helper accN (2^ (suc n) + (m + accP)) bc
  ≡⟨ subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (m + accP + ((2^ n) + ((2^ n) + zero))) bc) (+-comm (m + accP) ((2^ n) + ((2^ n) + zero))) refl ⟩
    BC-Lazy-to-Nat-helper accN (m + accP) (step2 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning


BC-Lazy-to-Nat-helper-accN : {m n accN accP : ℕ} {bc : BC-Lazy n} → (nnBC : NonNeg-BC-Lazy {n} (m + accN) accP bc) → BC-Lazy-to-Nat-helper accN accP bc ≡ m + BC-Lazy-to-Nat-helper (m + accN) accP bc
BC-Lazy-to-Nat-helper-accN {m} {n} {accN} {accP} {end} (NN-end x) = helper accN accP m x
  where
    helper : (accN' accP' m' : ℕ) → m' + accN' ≤ accP' → accP' ∸ accN' ≡ m' + (accP' ∸ (m' + accN'))
    helper zero zero zero z≤n = refl
    helper zero zero (suc m') ()
    helper zero (suc accP') zero z≤n = refl
    helper zero (suc accP') (suc m') (s≤s H) = cong suc (helper zero accP' m' H)
    helper (suc accN') zero zero ()
    helper (suc accN') zero (suc m') ()
    helper (suc accN') (suc accP') zero (s≤s H) = refl
    helper (suc accN') (suc accP') (suc m') (s≤s H) rewrite +-suc m' accN' = helper accN' accP' (suc m') H
BC-Lazy-to-Nat-helper-accN {m} {n} {accN} {accP} {step-1 bc} (NN-step-1 nnBC) =
  begin
    BC-Lazy-to-Nat-helper accN accP (step-1 bc)
  ≡⟨ subst
    (λ z →
       BC-Lazy-to-Nat-helper z accP bc ≡
       BC-Lazy-to-Nat-helper ((2^ n) + accN) accP bc)
    (+-comm (2^ n) accN) refl ⟩
    BC-Lazy-to-Nat-helper (2^ n + accN) accP bc
  ≡⟨ BC-Lazy-to-Nat-helper-accN {m} {suc n} {(2^ n) + accN} {accP} {bc}
    (subst (λ z → NonNeg-BC-Lazy z accP bc) (swap-assoc (2^ n) m accN) nnBC) ⟩
    m + BC-Lazy-to-Nat-helper (m + ((2^ n) + accN)) accP bc
  ≡⟨ cong (m +_) (subst (λ z → BC-Lazy-to-Nat-helper z accP bc ≡ BC-Lazy-to-Nat-helper (2^ n + (m + accN)) accP bc) (swap-assoc (2^ n) m accN) refl) ⟩
    m + BC-Lazy-to-Nat-helper (2^ n + (m + accN)) accP bc
  ≡⟨ subst (λ z → m + BC-Lazy-to-Nat-helper z accP bc ≡ m + BC-Lazy-to-Nat-helper (m + accN + (2^ n)) accP bc) (+-comm (m + accN) (2^ n)) refl ⟩
    m + BC-Lazy-to-Nat-helper (m + accN + (2^ n)) accP bc
  ≡⟨⟩
    m + BC-Lazy-to-Nat-helper (m + accN) accP (step-1 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
BC-Lazy-to-Nat-helper-accN {m} {n} {accN} {accP} {step0 bc} (NN-step0 nnBC) = BC-Lazy-to-Nat-helper-accN {m} {suc n} {accN} {accP} {bc} nnBC
BC-Lazy-to-Nat-helper-accN {m} {n} {accN} {accP} {step1 bc} (NN-step1 nnBC) =
  begin
    BC-Lazy-to-Nat-helper accN accP (step1 bc)
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN (accP + (2^ n)) bc
  ≡⟨ BC-Lazy-to-Nat-helper-accN {m} {suc n} {accN} {accP + 2^ n} {bc} (subst (λ z → NonNeg-BC-Lazy (m + accN) z bc) (+-comm (2^ n) accP) nnBC) ⟩
    m + BC-Lazy-to-Nat-helper (m + accN) (accP + (2^ n)) bc
  ≡⟨⟩
    m + BC-Lazy-to-Nat-helper (m + accN) accP (step1 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
BC-Lazy-to-Nat-helper-accN {m} {n} {accN} {accP} {step2 bc} (NN-step2 nnBC) = BC-Lazy-to-Nat-helper-accN {m} {suc n} {accN} {accP + 2^ (suc n)} {bc} (subst (λ z → NonNeg-BC-Lazy (m + accN) z bc) (+-comm ((2^ n) + 1 * (2^ n)) accP) nnBC)



-- 
-- Adding the same value `m` to both accumulators (accN/ accP) results in NO change to the ℕ-representation.
BC-Lazy-to-Nat-add-sub : {m n accN accP : ℕ} (bc : BC-Lazy n) → BC-Lazy-to-Nat-helper (accN + m) (accP + m) bc ≡ BC-Lazy-to-Nat-helper accN accP bc
BC-Lazy-to-Nat-add-sub {m} {n} {accN} {accP} end =
  begin
    BC-Lazy-to-Nat-helper {m} (accN + m) (accP + m) end
  ≡⟨⟩
    accP + m ∸ (accN + m)
  ≡⟨ sym (∸-+-assoc (accP + m) accN m) ⟩
    accP + m ∸ accN ∸ m
  ≡⟨ ∸-+-assoc (accP + m) accN m ⟩
    accP + m ∸ (accN + m)
  ≡⟨ cong (_∸ (accN + m)) (+-comm accP m) ⟩
    m + accP ∸ (accN + m)
  ≡⟨ cong (m + accP ∸_) (+-comm accN m) ⟩
    m + accP ∸ (m + accN)
  ≡⟨ [m+n]∸[m+o]≡n∸o m accP accN ⟩
    accP ∸ accN
  ≡⟨⟩
    BC-Lazy-to-Nat-helper {m} accN accP end
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
BC-Lazy-to-Nat-add-sub {m} {n} {accN} {accP} (step-1 bc) =
  begin
    BC-Lazy-to-Nat-helper (accN + m) (accP + m) (step-1 bc)
  ≡⟨⟩
    BC-Lazy-to-Nat-helper (accN + m + 2^ n) (accP + m) bc
  ≡⟨ subst (λ z → BC-Lazy-to-Nat-helper z (accP + m) bc ≡ BC-Lazy-to-Nat-helper (accN + 2^ n + m) (accP + m) bc) (m+n+k=m+k+n accN (2^ n) m) refl ⟩
    BC-Lazy-to-Nat-helper (accN + 2^ n + m) (accP + m) bc
  ≡⟨ BC-Lazy-to-Nat-add-sub {m} {suc n} {accN + 2^ n} {accP} bc ⟩
    BC-Lazy-to-Nat-helper accN accP (step-1 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
BC-Lazy-to-Nat-add-sub {m} {n} {accN} {accP} (step0 bc) = BC-Lazy-to-Nat-add-sub {m} {suc n} {accN} {accP} bc
BC-Lazy-to-Nat-add-sub {m} {n} {accN} {accP} (step1 bc) =
  begin
    BC-Lazy-to-Nat-helper (accN + m) (accP + m) (step1 bc)
  ≡⟨⟩
    BC-Lazy-to-Nat-helper (accN + m) (accP + m + 2^ n) bc
  ≡⟨ subst (λ z → BC-Lazy-to-Nat-helper (accN + m) z bc ≡ BC-Lazy-to-Nat-helper (accN + m) (accP + 2^ n + m) bc) (m+n+k=m+k+n accP (2^ n) m) refl ⟩
    BC-Lazy-to-Nat-helper (accN + m) (accP + 2^ n + m) bc
  ≡⟨ BC-Lazy-to-Nat-add-sub {m} {suc n} {accN} {accP + (2^ n)} bc ⟩
    BC-Lazy-to-Nat-helper accN accP (step1 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
BC-Lazy-to-Nat-add-sub {m} {n} {accN} {accP} (step2 bc) =
  begin
    BC-Lazy-to-Nat-helper (accN + m) (accP + m) (step2 bc)
  ≡⟨⟩
    BC-Lazy-to-Nat-helper (accN + m) (accP + m + 2^ (suc n)) bc
  ≡⟨ subst (λ z → BC-Lazy-to-Nat-helper (accN + m) z bc ≡ BC-Lazy-to-Nat-helper (accN + m) (accP + 2^ (suc n) + m) bc) (m+n+k=m+k+n accP (2^ suc n) m) refl ⟩
    BC-Lazy-to-Nat-helper (accN + m) (accP + 2^ (suc n) + m) bc
  ≡⟨ BC-Lazy-to-Nat-add-sub {m} {suc n} {accN} {accP + (2^ suc n)} bc ⟩
    BC-Lazy-to-Nat-helper accN accP (step2 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning









NonNeg-BC-Lazy-add-sub : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy accN accP bc → NonNeg-BC-Lazy (accN + m) (accP + m) bc
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} end (NN-end x) = NN-end (m≤n→m+k≤n+k accN accP m x)
  where
    m≤n→m+k≤n+k : (m' n' k' : ℕ) → m' ≤ n' → m' + k' ≤ n' + k'
    m≤n→m+k≤n+k m' n' zero H rewrite +-comm m' 0 rewrite +-comm n' 0 = H
    m≤n→m+k≤n+k zero zero (suc k') H = n≤n (suc k')
    m≤n→m+k≤n+k zero (suc n') (suc k') H rewrite +-comm (suc n') (suc k') = n≤n+m (suc n') (suc k')
    m≤n→m+k≤n+k (suc m') (suc n') (suc k') H = s≤s (m≤n→m+k≤n+k m' n' (suc k') (s≤s⁻¹ H))
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) = NN-step-1 (subst (λ z → NonNeg-BC-Lazy z (accP + m) bc) (+-assoc (2^ n) accN m) (NonNeg-BC-Lazy-add-sub {m} {suc n} {2^ n + accN} {accP} bc nn))
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} (step0 bc) (NN-step0 nn) = NN-step0 (NonNeg-BC-Lazy-add-sub bc nn)
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} (step1 bc) (NN-step1 nn) = NN-step1 (subst (λ z → NonNeg-BC-Lazy (accN + m) z bc) (+-assoc (2^ n) accP m) (NonNeg-BC-Lazy-add-sub {m} {suc n} {accN} {2^ n + accP} bc nn))
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} (step2 bc) (NN-step2 nn) = NN-step2 ((subst (λ z → NonNeg-BC-Lazy (accN + m) z bc) (+-assoc (2^ suc n) accP m) (NonNeg-BC-Lazy-add-sub {m} {suc n} {accN} {2^ suc n + accP} bc nn)))

NonNeg-BC-Lazy-sub-add : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy (accN + m) (accP + m) bc → NonNeg-BC-Lazy accN accP bc
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} end (NN-end x) = NN-end {n} {accN} {accP} (m+k≤n+k→m≤n accN accP m x)
  where
    m+k≤n+k→m≤n : (m n k : ℕ) → m + k ≤ n + k → m ≤ n
    m+k≤n+k→m≤n zero zero zero z≤n = z≤n
    m+k≤n+k→m≤n zero zero (suc k) (s≤s H) = z≤n
    m+k≤n+k→m≤n zero (suc n) zero z≤n = z≤n
    m+k≤n+k→m≤n zero (suc n) (suc k) (s≤s H) = z≤n
    m+k≤n+k→m≤n (suc m) zero zero ()
    m+k≤n+k→m≤n (suc m) zero (suc k) (s≤s H) = ⊥-elim (absurd {m} {k} H)
      where
        absurd : {m' k' : ℕ} → m' + suc k' ≤ k' → ⊥
        absurd {zero} {zero} ()
        absurd {zero} {suc k'} (s≤s G) = absurd {zero} {k'} G
        absurd {suc m'} {zero} ()
        absurd {suc m'} {suc k'} (s≤s G) rewrite +-suc m' (suc k') = absurd {suc m'} {k'} G
    m+k≤n+k→m≤n (suc m) (suc n) zero (s≤s H) = s≤s (m+k≤n+k→m≤n m n zero H)
    m+k≤n+k→m≤n (suc m) (suc n) (suc k) (s≤s H) = s≤s (m+k≤n+k→m≤n m n (suc k) H)
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} (step-1 bc) (NN-step-1 nnBC) = NN-step-1 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-sub-add {m} {suc n} {(2^ n) + accN} {accP} bc (subst (λ z → NonNeg-BC-Lazy z (accP + m) bc) (sym (+-assoc (2^ n) accN m)) nnBC))
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} (step0 bc) (NN-step0 nnBC) = NN-step0 (NonNeg-BC-Lazy-sub-add bc nnBC)
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} (step1 bc) (NN-step1 nnBC) = NN-step1 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-sub-add {m} {suc n} {accN} {(2^ n) + accP} bc (subst (λ z → NonNeg-BC-Lazy (accN + m) z bc) (sym (+-assoc (2^ n) accP m)) nnBC))
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} (step2 bc) (NN-step2 nnBC) = NN-step2 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-sub-add {m} {suc n} {accN} {(2^ suc n) + accP} bc ((subst (λ z → NonNeg-BC-Lazy (accN + m) z bc) (sym (+-assoc ((2^ n) + 1 * (2^ n)) accP m)) nnBC)))


BC-Lazy-to-Nat-accN-comm : {n accN accN' accP : ℕ} (bc : BC-Lazy n) → BC-Lazy-to-Nat-helper (accN + accN') accP bc ≡ BC-Lazy-to-Nat-helper (accN' + accN) accP bc
BC-Lazy-to-Nat-accN-comm {_} {accN} {accN'} _ rewrite +-comm accN accN' = refl


NonNeg-accN-comm-app : {n accN accN' accP : ℕ} {bc : BC-Lazy n} → NonNeg-BC-Lazy (accN + accN') accP bc → NonNeg-BC-Lazy (accN' + accN) accP bc
NonNeg-accN-comm-app {_} {accN} {accN'} nz rewrite +-comm accN accN' = nz

NonNeg-accP-comm-app : {n accN accP accP' : ℕ} {bc : BC-Lazy n} → NonNeg-BC-Lazy accN (accP + accP') bc → NonNeg-BC-Lazy accN (accP' + accP) bc
NonNeg-accP-comm-app {_} {_} {accP} {accP'} nz rewrite +-comm accP accP' = nz


NonNeg-BC-Lazy-accN : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy (accN + m) accP bc → NonNeg-BC-Lazy accN accP bc
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} end (NN-end x) = NN-end {n} {accN} {accP} (≤-trans (n≤n+m m accN) x)
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) = NN-step-1 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-accN {m} {suc n} {(2^ n) + accN} {accP} bc (subst (λ z → NonNeg-BC-Lazy z accP bc) (sym (+-assoc (2^ n) accN m)) nn))
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} (step0 bc) (NN-step0 nn) = NN-step0 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-accN bc nn)
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} (step1 bc) (NN-step1 nn) = NN-step1 (NonNeg-BC-Lazy-accN bc nn)
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} (step2 bc) (NN-step2 nn) = NN-step2 (NonNeg-BC-Lazy-accN bc nn)






















--
-- CORRECTNESS: Of all the increment/ decrement functions.
-- We show correctness for each function in two steps:
-- 1) By proving that the expected effect of a function is reflected
--    in the accumulator (`accN`/ `accP`) of the `BC-Lazy-to-Nat-helper`
--    function.
-- 2) By showing that this directly implies the same effect on a complete
--    counter (i.e. a counter starting at bit with index zero).
-- 
-- NOTE: In the case of decrement, we ensure that the current value of
-- the counter is sufficiently high to ensure non-negative values.
--

-- 
-- basicIncrement: add `2^ n` to the ℕ-representation (where `n` is the current bit index)
-- 
-- 
basicIncrement-correct' : {n accN accP : ℕ} {bc : BC-Lazy n} → BC-Lazy-to-Nat-helper accN accP (basicIncrement bc) ≡ BC-Lazy-to-Nat-helper accN (accP + (2^ n)) bc
basicIncrement-correct' {n} {accN} {accP} {end} = refl
basicIncrement-correct' {n} {accN} {accP} {step-1 bc} = sym (BC-Lazy-to-Nat-add-sub {2^ n} {suc n} {accN} {accP} bc)
basicIncrement-correct' {n} {accN} {accP} {step0 bc} = refl
basicIncrement-correct' {n} {accN} {accP} {step1 bc} rewrite n+0≡n (2^ n) = subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (accP + (2^ n) + (2^ n)) bc) (+-assoc accP (2^ n) (2^ n)) refl
basicIncrement-correct' {n} {accN} {accP} {step2 end} = refl
basicIncrement-correct' {n} {accN} {accP} {step2 (step-1 bc)} = sym (BC-Lazy-to-Nat-add-sub {2^ (suc n)} {2+ n} {accN} {accP + (2^ n)} bc)
basicIncrement-correct' {n} {accN} {accP} {step2 (step0 bc)} = refl
basicIncrement-correct' {n} {accN} {accP} {step2 (step1 bc)} = subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (accP + (2^ n) + ((2^ n) + ((2^ n) + zero)) + ((2^ n) + ((2^ n) + zero))) bc) go refl
  where
    go : accP + (2^ n) + ((2^ n) + ((2^ n) + zero)) + ((2^ n) + ((2^ n) + zero)) ≡ accP + (2^ n) + ((2^ n) + ((2^ n) + zero) + ((2^ n) + ((2^ n) + zero) + zero))
    go =
      begin
        accP + (2^ n) + ((2^ n) + ((2^ n) + zero)) + ((2^ n) + ((2^ n) + zero))
      ≡⟨ +-assoc (accP + 2^ n) (2^ (suc n)) ((2^ n) + ((2^ n) + zero)) ⟩
        accP + (2^ n) + ((2^ (suc n)) + (2^ (suc n)))
      ≡⟨ subst (λ z → accP + (2^ n) + z ≡ accP + (2^ n) + (2^ (suc n) + (2^ (suc n) + zero))) (cong ((2^ suc n) +_) (+-comm (2^ (suc n)) zero)) refl ⟩
        accP + (2^ n) + (2^ (suc n) + (2^ (suc n) + zero))
      ∎
      where open Relation.Binary.PropositionalEquality.≡-Reasoning
basicIncrement-correct' {n} {accN} {accP} {step2 (step2 bc)} = basicIncrement-correct' {2+ n} {accN} {accP + (2^ n) + (2^ suc n)} {bc}

basicIncrement-correct : (bc : BC-Lazy 0) → (nnBC : NonNeg-BC-Lazy 0 0 bc) → BC-Lazy-to-Nat (basicIncrement bc) ≡ suc (BC-Lazy-to-Nat bc)
basicIncrement-correct bc nnBC =
  begin
    BC-Lazy-to-Nat (basicIncrement bc)
  ≡⟨ basicIncrement-correct' {0} {0} {0} {bc} ⟩
    BC-Lazy-to-Nat-helper 0 (0 + (2^ 0)) bc
  ≡⟨ sym (BC-Lazy-to-Nat-helper-accP nnBC) ⟩
    suc (BC-Lazy-to-Nat bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- 
-- firstTwoIncrement: No effect on the ℕ-representation
-- 
-- 
firstTwoIncrement-correct' : {n accN accP : ℕ} (bc : BC-Lazy n) → BC-Lazy-to-Nat-helper accN accP (firstTwoIncrement bc) ≡ BC-Lazy-to-Nat-helper accN accP bc
firstTwoIncrement-correct' {n} {accN} {accP} end = refl
firstTwoIncrement-correct' {n} {accN} {accP} (step-1 bc) = firstTwoIncrement-correct' bc
firstTwoIncrement-correct' {n} {accN} {accP} (step0 bc) = firstTwoIncrement-correct' bc
firstTwoIncrement-correct' {n} {accN} {accP} (step1 bc) = firstTwoIncrement-correct' bc
firstTwoIncrement-correct' {n} {accN} {accP} (step2 end) = refl
firstTwoIncrement-correct' {n} {accN} {accP} (step2 (step-1 bc)) = sym (BC-Lazy-to-Nat-add-sub {2^ (suc n)} {2+ n} {accN} {accP} bc)
firstTwoIncrement-correct' {n} {accN} {accP} (step2 (step0 bc)) = refl
firstTwoIncrement-correct' {n} {accN} {accP} (step2 (step1 bc)) rewrite n+0≡n (2^ n + ((2^ n) + zero)) = subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (accP + ((2^ n) + ((2^ n) + 0)) + ((2^ n) + ((2^ n) + 0))) bc) (+-assoc accP ((2^ n) + ((2^ n) + 0)) ((2^ n) + ((2^ n) + 0))) refl
firstTwoIncrement-correct' {n} {accN} {accP} (step2 (step2 bc)) = basicIncrement-correct' {suc n} {accN} {accP} {step2 bc}

firstTwoIncrement-correct : (bc : BC-Lazy 0) → BC-Lazy-to-Nat (firstTwoIncrement bc) ≡ BC-Lazy-to-Nat bc
firstTwoIncrement-correct bc = firstTwoIncrement-correct' {0} {0} {0} bc

-- 
-- lazyIncrement: add 1 to the ℕ-representation.
-- 
-- 
lazyIncrement-correct : {bc : BC-Lazy 0} → NonNeg-BC-Lazy {0} 0 0 bc → BC-Lazy-to-Nat (lazyIncrement bc) ≡ suc (BC-Lazy-to-Nat bc)
lazyIncrement-correct {end} (NN-end x) = refl
lazyIncrement-correct {step-1 bc} (NN-step-1 nnBC) =
  begin
    BC-Lazy-to-Nat (lazyIncrement (step-1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper 0 0 (lazyIncrement (step-1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper 0 0 (firstTwoIncrement bc)
  ≡⟨ firstTwoIncrement-correct' {1} {0} {0} bc ⟩
    BC-Lazy-to-Nat-helper 0 0 bc
  ≡⟨ BC-Lazy-to-Nat-helper-accN {1} {1} {0} {0} {bc} nnBC ⟩
    suc (BC-Lazy-to-Nat-helper 0 0 (step-1 bc))
  ≡⟨⟩
    suc (BC-Lazy-to-Nat (step-1 bc))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lazyIncrement-correct {step0 bc} (NN-step0 nnBC) =
  begin
    BC-Lazy-to-Nat (lazyIncrement (step0 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper 0 0 (lazyIncrement (step0 bc))
  ≡⟨ firstTwoIncrement-correct' {1} {0} {1} bc ⟩
    BC-Lazy-to-Nat-helper 0 1 (step0 bc)
  ≡⟨ sym (BC-Lazy-to-Nat-helper-accP {1} {1} {0} {0} {bc} nnBC) ⟩
    suc (BC-Lazy-to-Nat-helper 0 0 (step0 bc))
  ≡⟨⟩
    suc (BC-Lazy-to-Nat (step0 bc))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lazyIncrement-correct {step1 bc} (NN-step1 nnBC) =
  begin
    BC-Lazy-to-Nat (lazyIncrement (step1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper {1} 0 0 (basicIncrement bc)
  ≡⟨ basicIncrement-correct' {1} {0} {0} {bc} ⟩
    BC-Lazy-to-Nat-helper {1} 0 2 bc
  ≡⟨ sym (BC-Lazy-to-Nat-helper-accP nnBC) ⟩
    suc (BC-Lazy-to-Nat-helper {1} 0 1 bc)
  ≡⟨⟩
    suc (BC-Lazy-to-Nat (step1 bc))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lazyIncrement-correct {step2 bc} (NN-step2 nnBC) =
  begin
    BC-Lazy-to-Nat (lazyIncrement (step2 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat (step1 (basicIncrement bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper {0} 0 0 (step1 (basicIncrement bc))
  ≡⟨ sym (BC-Lazy-to-Nat-helper-accP {1} {1} {0} {0} {basicIncrement bc} (lemma-basicIncrement[NonNeg-BC-Lazy] bc nnBC)) ⟩
    suc (BC-Lazy-to-Nat-helper 0 0 (basicIncrement bc))
  ≡⟨ cong suc (basicIncrement-correct' {1} {0} {0} {bc}) ⟩
    suc (BC-Lazy-to-Nat-helper {0} 0 0 (step2 bc))
  ≡⟨⟩
    suc (BC-Lazy-to-Nat (step2 bc))
  ∎
  where
    open Relation.Binary.PropositionalEquality.≡-Reasoning

    lemma-basicIncrement[NonNeg-BC-Lazy] : {n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy accN (accP + 2^ n) bc → NonNeg-BC-Lazy accN accP (basicIncrement bc)
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} end (NN-end x) = NN-step1 {n} {accN} {accP} {end} (NN-end {suc n} {accN} {2^ n + accP} (subst (accN ≤_) (+-comm accP (2^ n)) x))
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} (step-1 bc) (NN-step-1 nnBC) = NN-step0 {n} {accN} {accP} (NonNeg-BC-Lazy-sub-add {2^ n} {suc n} {accN} {accP} bc (subst (λ z → NonNeg-BC-Lazy z (accP + 2^ n) bc) (+-comm (2^ n) accN) nnBC))
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} (step0 bc) (NN-step0 nnBC) = NN-step1 {n} {accN} {accP} {bc} (subst (λ z → NonNeg-BC-Lazy accN z bc) (+-comm accP (2^ n)) nnBC)
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} (step1 bc) (NN-step1 nnBC) = NN-step2 {n} {accN} {accP} {bc} (subst (λ z → NonNeg-BC-Lazy accN z bc) (+-comm accP (2^ suc n)) (subst (λ z → NonNeg-BC-Lazy accN z bc) (((2^ n) + (accP + 2^ n)) ≡⟨ sym (+-assoc (2^ n) accP (2^ n)) ⟩ (2^ n + accP + 2^ n) ≡⟨ +-comm (2^ n + accP) (2^ n) ⟩ (2^ n + (2^ n + accP)) ≡⟨ sym (+-assoc (2^ n) (2^ n) accP) ⟩ (2^ n + 2^ n + accP)  ≡⟨ subst (λ z → z + accP ≡ 2^ (suc n) + accP) (sym (2^n+2^n n)) refl ⟩ +-comm (2^ (suc n)) accP) nnBC))
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} (step2 end) (NN-step2 (NN-end x)) = NN-step1 (NN-step1 (NN-end (subst (λ z → accN ≤ 2^ (suc n) + z) (+-comm accP (2^ n)) x)))
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} (step2 (step-1 bc)) (NN-step2 (NN-step-1 nnBC)) = NN-step1 {n} {accN} {accP} {step0 bc} (NN-step0 {suc n} {accN} {(2^ n) + accP} {bc} (NonNeg-BC-Lazy-sub-add {2^ (suc n)} {2+ n} {accN} {(2^ n) + accP} bc (subst (λ z → NonNeg-BC-Lazy z (2^ n + accP + 2^ (suc n)) bc) (+-comm (2^ (suc n)) accN) (subst (λ z → NonNeg-BC-Lazy (2^ (suc n) + accN) z bc) ((2^ (suc n) + (accP + 2^ n)) ≡⟨ +-comm (2^ (suc n)) (accP + 2^ n) ⟩ cong (_+ (2^ suc n)) (+-comm accP (2^ n))) nnBC))))
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} (step2 (step0 bc)) (NN-step2 (NN-step0 nnBC)) = NN-step1 {n} {accN} {accP} {step1 bc} (NN-step1 {suc n} {accN} {2^ n + accP} {bc} (subst (λ z → NonNeg-BC-Lazy accN (2^ (suc n) + z) bc) (+-comm accP (2^ n)) nnBC))
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} (step2 (step1 bc)) (NN-step2 (NN-step1 nnBC)) = NN-step1 {n} {accN} {accP} {step2 bc} (NN-step2 {suc n} {accN} {2^ n + accP} {bc} (subst (λ z → NonNeg-BC-Lazy accN z bc) go nnBC))
      where
        go : (2^ (suc n)) + ((2^ (suc n)) + (accP + (2^ n))) ≡ (2^ (suc n)) + ((2^ (suc n)) + zero) + ((2^ n) + accP)
        go =
          begin
            (2^ suc n) + ((2^ suc n) + (accP + (2^ n)))
          ≡⟨ subst (λ z → (2^ suc n) + ((2^ suc n) + (accP + (2^ n))) ≡ (2^ suc n) + ((2^ suc n) + z)) (+-comm accP (2^ n)) refl ⟩
            (2^ suc n) + ((2^ suc n) + ((2^ n) + accP))
          ≡⟨ subst (λ z → (2^ suc n) + (z + ((2^ n) + accP)) ≡ (2^ suc n) + (((2^ suc n) + zero) + ((2^ n) + accP))) (+-comm (2^ suc n) zero) refl ⟩
            (2^ suc n) + (((2^ suc n) + zero) + ((2^ n) + accP))
          ≡⟨ sym (+-assoc (2^ suc n) ((2^ suc n) + zero) ((2^ n) + accP)) ⟩
            (2^ suc n) + ((2^ suc n) + zero) + ((2^ n) + accP)
          ∎
    lemma-basicIncrement[NonNeg-BC-Lazy] {n} {accN} {accP} (step2 (step2 bc)) (NN-step2 (NN-step2 nnBC)) = NN-step1 {n} {accN} {accP} {step1 (basicIncrement bc)} (NN-step1 {suc n} {accN} {(2^ n) + accP} {basicIncrement bc} (lemma-basicIncrement[NonNeg-BC-Lazy] {2+ n} {accN} {2^ suc n + (2^ n + accP)} bc (subst (λ z → NonNeg-BC-Lazy accN z bc) go nnBC)))
      where
        go : (2^ n) + ((2^ n) + zero) + ((2^ n) + ((2^ n) + zero) + zero) + ((2^ n) + ((2^ n) + zero) + (accP + (2^ n))) ≡ (2^ n) + ((2^ n) + zero) + ((2^ n) + accP) + ((2^ n) + ((2^ n) + zero) + ((2^ n) + ((2^ n) + zero) + zero))
        go =
          begin
            (2^ 2+ n) + (2^ suc n + (accP + (2^ n)))
          ≡⟨ subst (λ z → (2^ 2+ n) + (2^ suc n + z) ≡ (2^ 2+ n) + (2^ suc n + ((2^ n) + accP))) (+-comm (2^ n) accP) refl ⟩
            (2^ (2+ n)) + (2^ suc n + ((2^ n) + accP))
          ≡⟨ +-comm (2^ 2+ n) ((2^ suc n) + ((2^ n) + accP)) ⟩
            2^ suc n + ((2^ n) + accP) + (2^ (2+ n))
          ∎
          where open Relation.Binary.PropositionalEquality.≡-Reasoning


-- 
-- basicDecrement: Subtract 2^ n from the ℕ-representation
-- 
-- 
basicDecrement-correct : {n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy (accN + 2^ n) accP bc → BC-Lazy-to-Nat-helper accN accP (basicDecrement bc) ≡ BC-Lazy-to-Nat-helper accN accP bc ∸ 2^ n
basicDecrement-correct {n} {accN} {accP} end (NN-end x) = sym (∸-+-assoc accP accN (2^ n))
basicDecrement-correct {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) =
  begin
    BC-Lazy-to-Nat-helper accN accP (basicDecrement (step-1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN accP (basicDecrement bc)
  ≡⟨ basicDecrement-correct {suc n} {accN} {accP} bc (subst (λ z → NonNeg-BC-Lazy z accP bc) (2^ n + (accN + 2^ n) ≡⟨ +-comm (2^ n) (accN + 2^ n) ⟩ accN + (2^ n) + (2^ n) ≡⟨ (+-assoc accN (2^ n) (2^ n)) ⟩ cong (accN +_) (cong (2^ n +_) (+-comm 0 (2^ n)))) nn) ⟩
    BC-Lazy-to-Nat-helper accN accP bc ∸ 2^ (suc n)
  ≡⟨ cong (_∸ (2^ suc n)) (BC-Lazy-to-Nat-helper-accN {2^ n} {suc n} {accN} {accP} {bc} (NonNeg-BC-Lazy-accN {2^ n} {suc n} {(2^ n) + accN} {accP} bc (subst (λ z → NonNeg-BC-Lazy z accP bc) (sym (+-assoc (2^ n) accN (2^ n))) nn))) ⟩
    2^ n + BC-Lazy-to-Nat-helper (2^ n + accN) accP bc ∸ 2^ (suc n)
  ≡⟨ cong ((2^ n) + BC-Lazy-to-Nat-helper ((2^ n) + accN) accP bc ∸_) (sym (2^n+2^n n)) ⟩
    2^ n + BC-Lazy-to-Nat-helper (2^ n + accN) accP bc ∸ (2^ n + 2^ n)
  ≡⟨ sym (∸-+-assoc ((2^ n) + BC-Lazy-to-Nat-helper ((2^ n) + accN) accP bc) (2^ n) (2^ n)) ⟩
    (2^ n + BC-Lazy-to-Nat-helper (2^ n + accN) accP bc ∸ 2^ n) ∸ 2^ n
  ≡⟨ cong (_∸ (2^ n)) (m+n∸m≡n (2^ n) (BC-Lazy-to-Nat-helper ((2^ n) + accN) accP bc)) ⟩
    BC-Lazy-to-Nat-helper (2^ n + accN) accP bc ∸ (2^ n)
  ≡⟨ cong (_∸ 2^ n) (BC-Lazy-to-Nat-accN-comm {suc n} {2^ n} {accN} {accP} bc) ⟩
    BC-Lazy-to-Nat-helper (accN + 2^ n) accP bc ∸ (2^ n)
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN accP (step-1 bc) ∸ (2^ n)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
basicDecrement-correct {n} {accN} {accP} (step0 bc) (NN-step0 nn) =
  begin
    BC-Lazy-to-Nat-helper accN accP (basicDecrement (step0 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper (accN + 2^ n) accP bc
  ≡⟨ BC-Lazy-to-Nat-accN-comm {suc n} {accN} {2^ n} {accP} bc ⟩
    BC-Lazy-to-Nat-helper (2^ n + accN) accP bc
  ≡⟨ sym (m+n∸m≡n (2^ n) (BC-Lazy-to-Nat-helper ((2^ n) + accN) accP bc)) ⟩
    2^ n + BC-Lazy-to-Nat-helper (2^ n + accN) accP bc ∸ (2^ n)
  ≡⟨ cong (_∸ (2^ n)) (sym (BC-Lazy-to-Nat-helper-accN {2^ n} {suc n} {accN} {accP} {bc} (NonNeg-accN-comm-app {suc n} {accN} {2^ n} {accP} {bc} nn))) ⟩
    BC-Lazy-to-Nat-helper accN accP bc ∸ (2^ n)
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN accP (step0 bc) ∸ (2^ n)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
basicDecrement-correct {n} {accN} {accP} (step1 bc) (NN-step1 nn) =
  begin
    BC-Lazy-to-Nat-helper accN accP (basicDecrement (step1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN accP bc
  ≡⟨ sym (m+n∸m≡n (2^ n) (BC-Lazy-to-Nat-helper accN accP bc)) ⟩
    2^ n + BC-Lazy-to-Nat-helper accN accP bc ∸ (2^ n)
  ≡⟨ cong (_∸ (2^ n)) (BC-Lazy-to-Nat-helper-accP {2^ n} {suc n} {accN} {accP} {bc} (NonNeg-BC-Lazy-sub-add {2^ n} {suc n} {accN} {accP} bc (NonNeg-accP-comm-app {suc n} {accN + 2^ n} {2^ n} {accP} {bc} nn))) ⟩
    BC-Lazy-to-Nat-helper accN (2^ n + accP) bc ∸ (2^ n)
  ≡⟨ cong (_∸ (2^ n)) (subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (accP + 2^ n) bc) (+-comm accP (2^ n)) refl) ⟩
    BC-Lazy-to-Nat-helper accN (accP + 2^ n) bc ∸ (2^ n)
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN accP (step1 bc) ∸ (2^ n)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
basicDecrement-correct {n} {accN} {accP} (step2 bc) (NN-step2 nn) =
  begin
    BC-Lazy-to-Nat-helper accN accP (basicDecrement (step2 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN (accP + 2^ n) bc
  ≡⟨ sym (m+n∸m≡n (2^ n) (BC-Lazy-to-Nat-helper accN (accP + (2^ n)) bc)) ⟩
    2^ n + BC-Lazy-to-Nat-helper accN (accP + 2^ n) bc ∸ 2^ n
  ≡⟨ cong (_∸ (2^ n)) (BC-Lazy-to-Nat-helper-accP {2^ n} {suc n} {accN} {accP + 2^ n} {bc} (NonNeg-BC-Lazy-sub-add {2^ n} {suc n} {accN} {accP + 2^ n} bc (subst (λ z → NonNeg-BC-Lazy (accN + 2^ n) z bc) (2^ (suc n) + accP ≡⟨ +-comm (2^ suc n) accP ⟩ accP + (2^ suc n) ≡⟨ sym (+-assoc accP (2^ n) (2^ n + 0)) ⟩ cong (accP + (2^ n) +_) (+-comm (2^ n) 0)) nn))) ⟩
    BC-Lazy-to-Nat-helper accN (2^ n + (accP + 2^ n)) bc ∸ 2^ n
  ≡⟨ cong (_∸ (2^ n)) (subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (accP + 2^ suc n) bc) (accP + 2^ (suc n) ≡⟨ +-comm accP (2^ suc n) ⟩ 2^ suc n + accP ≡⟨ +-assoc (2^ n) (2^ n + 0) accP ⟩ cong ((2^ n) +_) (2^ n + 0 + accP ≡⟨ +-comm (2^ n + 0) accP ⟩ cong (accP +_) (+-comm (2^ n) 0))) refl) ⟩
    BC-Lazy-to-Nat-helper accN (accP + 2^ (suc n)) bc ∸ (2^ n)
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN accP (step2 bc) ∸ (2^ n)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- 
-- firstBorrow: No effect on the ℕ-representation
-- 
-- 
firstBorrow-correct : {n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy accN accP bc → BC-Lazy-to-Nat-helper accN accP (firstBorrow bc) ≡ BC-Lazy-to-Nat-helper accN accP bc
firstBorrow-correct {_} {accN} {accP} end _ = refl
firstBorrow-correct {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) =
  begin
    BC-Lazy-to-Nat-helper accN accP (firstBorrow (step-1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN (accP + 2^ n) (basicDecrement bc)
  ≡⟨ basicDecrement-correct {suc n} {accN} {accP + 2^ n} bc (subst (λ z → NonNeg-BC-Lazy z (accP + 2^ n) bc) (2^ n + accN + 2^ n ≡⟨ +-assoc (2^ n) accN (2^ n) ⟩ 2^ n + (accN + 2^ n) ≡⟨ swap-assoc (2^ n) accN (2^ n) ⟩ cong (accN +_) (cong ((2^ n) +_) (+-comm 0 (2^ n)))) (NonNeg-BC-Lazy-add-sub {2^ n} {suc n} {(2^ n) + accN} {accP} bc nn)) ⟩
    BC-Lazy-to-Nat-helper accN (accP + 2^ n) bc ∸ 2^ suc n
  ≡⟨ cong (_∸ (2^ suc n)) (subst (λ z → BC-Lazy-to-Nat-helper accN z bc ≡ BC-Lazy-to-Nat-helper accN (2^ n + accP) bc) (+-comm (2^ n) accP) refl) ⟩
    BC-Lazy-to-Nat-helper accN (2^ n + accP) bc ∸ 2^ suc n
  ≡⟨ cong (_∸ (2^ suc n)) ((sym (BC-Lazy-to-Nat-helper-accP {2^ n} {suc n} {accN} {accP} {bc} (NonNeg-BC-Lazy-accN {2^ n} {suc n} {accN} {accP} bc (NonNeg-accN-comm-app {suc n} {2^ n} {accN} nn))))) ⟩
    (2^ n + BC-Lazy-to-Nat-helper accN accP bc) ∸ 2^ suc n
  ≡⟨ [m+n]∸[m+o]≡n∸o (2^ n) (BC-Lazy-to-Nat-helper accN accP bc) (2^ n + 0) ⟩
    BC-Lazy-to-Nat-helper accN accP bc ∸ (2^ n + 0)
  ≡⟨ cong (BC-Lazy-to-Nat-helper accN accP bc ∸_) (+-comm (2^ n) 0) ⟩
    BC-Lazy-to-Nat-helper accN accP bc ∸ 2^ n
  ≡⟨ cong (_∸ 2^ n) (BC-Lazy-to-Nat-helper-accN {2^ n} {suc n} {accN} {accP} {bc} nn) ⟩
    (2^ n + BC-Lazy-to-Nat-helper (2^ n + accN) accP bc) ∸ 2^ n
  ≡⟨ cong ((2^ n) + BC-Lazy-to-Nat-helper ((2^ n) + accN) accP bc ∸_) (+-comm 0 (2^ n)) ⟩
    (2^ n + BC-Lazy-to-Nat-helper (2^ n + accN) accP bc) ∸ (2^ n + 0)
  ≡⟨ [m+n]∸[m+o]≡n∸o (2^ n) (BC-Lazy-to-Nat-helper ((2^ n) + accN) accP bc) 0 ⟩
    BC-Lazy-to-Nat-helper (2^ n + accN) accP bc ∸ 0
  ≡⟨ subst (λ z → BC-Lazy-to-Nat-helper z accP bc ≡ BC-Lazy-to-Nat-helper (accN + (2^ n)) accP bc) (+-comm accN (2^ n)) refl ⟩
    BC-Lazy-to-Nat-helper accN accP (step-1 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
firstBorrow-correct {_} {accN} {accP} (step0 bc) (NN-step0 nn) = firstBorrow-correct bc nn
firstBorrow-correct {n} {accN} {accP} (step1 bc) (NN-step1 nn) rewrite +-comm accP (2^ n) = firstBorrow-correct bc nn
firstBorrow-correct {n} {accN} {accP} (step2 bc) (NN-step2 nn) rewrite +-comm accP (2^ suc n) = firstBorrow-correct bc nn

-- 
-- lazyDecrement: subtract 1 from the ℕ-representation.
-- 
-- 
lazyDecrement-correct : (bc : BC-Lazy 0) → NonNeg-BC-Lazy 1 0 bc → BC-Lazy-to-Nat-helper 0 0 (lazyDecrement bc) ≡ pred (BC-Lazy-to-Nat-helper 0 0 bc)
lazyDecrement-correct (step-1 bc) (NN-step-1 nn) =
  begin
    BC-Lazy-to-Nat-helper 0 0 (basicDecrement bc)
  ≡⟨ basicDecrement-correct {1} {0} {0} bc nn ⟩
    BC-Lazy-to-Nat-helper 0 0 bc ∸ 2
  ≡⟨ sym (∸-+-assoc (BC-Lazy-to-Nat-helper 0 0 bc) 1 1) ⟩
    (BC-Lazy-to-Nat-helper 0 0 bc ∸ 1) ∸ 1
  ≡⟨ cong (_∸ 1) (cong (_∸ 1) (BC-Lazy-to-Nat-helper-accN {1} {1} {0} {0} {bc} (NonNeg-BC-Lazy-accN {1} {1} {1} {0} bc nn))) ⟩
    BC-Lazy-to-Nat-helper 1 0 bc ∸ 1
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lazyDecrement-correct (step0 bc) (NN-step0 nn) =
  begin
    BC-Lazy-to-Nat-helper 0 1 (basicDecrement bc)
  ≡⟨ basicDecrement-correct {1} {0} {1} bc (NonNeg-BC-Lazy-add-sub {1} {1} {1} {0} bc nn) ⟩
    BC-Lazy-to-Nat-helper 0 1 bc ∸ 2
  ≡⟨ cong (_∸ 2) (sym (BC-Lazy-to-Nat-helper-accP {1} {1} {0} {0} {bc} (NonNeg-BC-Lazy-accN {1} {1} {0} {0} bc nn))) ⟩
    pred (BC-Lazy-to-Nat-helper 0 0 bc)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lazyDecrement-correct (step1 bc) (NN-step1 nn) =
  begin
    BC-Lazy-to-Nat-helper 0 0 (lazyDecrement (step1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper 0 0 (firstBorrow bc)
  ≡⟨ firstBorrow-correct {1} {0} {0} bc (NonNeg-BC-Lazy-sub-add {1} {1} {0} {0} bc nn) ⟩
    BC-Lazy-to-Nat-helper 0 0 bc
  ≡⟨ cong pred (BC-Lazy-to-Nat-helper-accP {1} {1} {0} {0} {bc} (NonNeg-BC-Lazy-sub-add {1} {1} {0} {0} bc nn)) ⟩
    pred (BC-Lazy-to-Nat-helper 0 1 bc)
  ≡⟨⟩
    pred (BC-Lazy-to-Nat-helper 0 0 (step1 bc))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lazyDecrement-correct (step2 bc) (NN-step2 nn) =
  begin
    BC-Lazy-to-Nat-helper 0 0 (lazyDecrement (step2 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper 0 1 (firstBorrow bc)
  ≡⟨ firstBorrow-correct {1} {0} {1} bc (NonNeg-BC-Lazy-sub-add {1} {1} {0} {1} bc nn) ⟩
    BC-Lazy-to-Nat-helper 0 1 bc
  ≡⟨ cong pred (BC-Lazy-to-Nat-helper-accP {1} {1} {0} {1} {bc} (NonNeg-BC-Lazy-sub-add {1} {1} {0} {1} bc nn)) ⟩
    pred (BC-Lazy-to-Nat-helper 0 2 bc)
  ≡⟨⟩
    pred (BC-Lazy-to-Nat-helper 0 0 (step2 bc))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

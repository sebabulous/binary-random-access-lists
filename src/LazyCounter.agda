open import Data.Nat
open import Data.Maybe
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; trans ; sym; subst)
open import Data.Nat.Properties
open import Data.Empty using (⊥ ; ⊥-elim)

open import Pow2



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
-- Non-negative and NonZero counters. `NonNeg-BC-Lazy` enforces that
-- the ℕ-representation is greater than or equal to 0, `NonZero-BC-Lazy`
-- enforces that it is strictly greater than zero.
--

data NonNeg-BC-Lazy {n : ℕ} (accN : ℕ) (accP : ℕ) : BC-Lazy n → Set where
  NN-end : accN ≤ accP → NonNeg-BC-Lazy {n} accN accP end
  NN-step-1 : {bc : BC-Lazy (suc n)} → NonNeg-BC-Lazy {suc n} (2^ n + accN) accP bc → NonNeg-BC-Lazy {n} accN accP (step-1 bc)
  NN-step0 : {bc : BC-Lazy (suc n)} → NonNeg-BC-Lazy {suc n} accN accP bc → NonNeg-BC-Lazy {n} accN accP (step0 bc)
  NN-step1 : {bc : BC-Lazy (suc n)} → NonNeg-BC-Lazy {suc n} accN (2^ n + accP) bc → NonNeg-BC-Lazy {n} accN accP (step1 bc)
  NN-step2 : {bc : BC-Lazy (suc n)} → NonNeg-BC-Lazy {suc n} accN (2^ (suc n) + accP) bc → NonNeg-BC-Lazy {n} accN accP (step2 bc)

data NonZero-BC-Lazy {n : ℕ} (accN accP : ℕ) : BC-Lazy n → Set where
  NZ-end : accN < accP → NonZero-BC-Lazy {n} accN accP end
  NZ-step-1 : {bc : BC-Lazy (suc n)} → NonZero-BC-Lazy {suc n} (2^ n + accN) accP bc → NonZero-BC-Lazy {n} accN accP (step-1 bc)
  NZ-step0 : {bc : BC-Lazy (suc n)} → NonZero-BC-Lazy {suc n} accN accP bc → NonZero-BC-Lazy {n} accN accP (step0 bc)
  NZ-step1 : {bc : BC-Lazy (suc n)} → NonZero-BC-Lazy {suc n} accN (2^ n + accP) bc → NonZero-BC-Lazy {n} accN accP (step1 bc)
  NZ-step2 : {bc : BC-Lazy (suc n)} → NonZero-BC-Lazy {suc n} accN (2^ (suc n) + accP) bc → NonZero-BC-Lazy {n} accN accP (step2 bc)

NonZero-BC-Lazy-correct : {n accN accP : ℕ} {bc : BC-Lazy n} → NonZero-BC-Lazy accN accP bc → BC-Lazy-to-Nat-helper accN accP bc > 0
NonZero-BC-Lazy-correct {n} {accN} {accP} {bc} (NZ-end x) = m>n→m∸n>0 accP accN x
  where
    m>n→m∸n>0 : (m k : ℕ) → m > k → m ∸ k > 0
    m>n→m∸n>0 zero zero ()
    m>n→m∸n>0 zero (suc k) ()
    m>n→m∸n>0 (suc m) zero (s≤s H) = s≤s H
    m>n→m∸n>0 (suc m) (suc k) (s≤s H) = m>n→m∸n>0 m k H
NonZero-BC-Lazy-correct {n} {accN} {accP} {step-1 bc} (NZ-step-1 nz) = NonZero-BC-Lazy-correct {suc n} {accN + (2^ n)} {accP} {bc} (subst (λ z → NonZero-BC-Lazy z accP bc) (+-comm (2^ n) accN) nz)
NonZero-BC-Lazy-correct (NZ-step0 nz) = NonZero-BC-Lazy-correct nz
NonZero-BC-Lazy-correct {n} {accN} {accP} {step1 bc} (NZ-step1 nz) = NonZero-BC-Lazy-correct {suc n} {accN} {accP + (2^ n)} {bc} (subst (λ z → NonZero-BC-Lazy accN z bc) (+-comm (2^ n) accP) nz)
NonZero-BC-Lazy-correct {n} {accN} {accP} {step2 bc} (NZ-step2 nz) = NonZero-BC-Lazy-correct {suc n} {accN} {accP + (2^ suc n)} {bc} (subst (λ z → NonZero-BC-Lazy accN z bc) (+-comm (2^ suc n) accP) nz)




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
-- Next follow a set of helper functions. These mostly target the accumulators
-- of `BC-Lazy-to-Nat-helper`, NonNeg-BC-Lazy and NonZero-BC-Lazy.
--

m+n+k=m+k+n : (m n k : ℕ) → m + n + k ≡ m + k + n
m+n+k=m+k+n m n k =
  begin
    m + n + k
  ≡⟨ +-assoc m n k ⟩
    m + (n + k)
  ≡⟨ cong (m +_) (+-comm n k) ⟩
    m + (k + n)
  ≡⟨ sym (+-assoc m k n) ⟩
    m + k + n
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

swap-assoc : (m n k : ℕ) → m + (n + k) ≡ n + (m + k)
swap-assoc m n k = m + (n + k) ≡⟨ sym (+-assoc m n k) ⟩ m + n + k ≡⟨ cong (_+ k) (+-comm m n) ⟩ +-assoc n m k
  where open Relation.Binary.PropositionalEquality.≡-Reasoning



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


m≤n→m+k≤n+k : (m n k : ℕ) → m ≤ n → m + k ≤ n + k
m≤n→m+k≤n+k m n zero H rewrite +-comm m 0 rewrite +-comm n 0 = H
m≤n→m+k≤n+k zero zero (suc k) H = n≤n (suc k)
m≤n→m+k≤n+k zero (suc n) (suc k) H rewrite +-comm (suc n) (suc k) = n≤n+m (suc n) (suc k)
m≤n→m+k≤n+k (suc m) (suc n) (suc k) H = s≤s (m≤n→m+k≤n+k m n (suc k) (s≤s⁻¹ H))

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




















NonNeg-BC-Lazy-add-sub : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy accN accP bc → NonNeg-BC-Lazy (accN + m) (accP + m) bc
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} end (NN-end x) = NN-end (m≤n→m+k≤n+k accN accP m x)
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) = NN-step-1 (subst (λ z → NonNeg-BC-Lazy z (accP + m) bc) (+-assoc (2^ n) accN m) (NonNeg-BC-Lazy-add-sub {m} {suc n} {2^ n + accN} {accP} bc nn))
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} (step0 bc) (NN-step0 nn) = NN-step0 (NonNeg-BC-Lazy-add-sub bc nn)
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} (step1 bc) (NN-step1 nn) = NN-step1 (subst (λ z → NonNeg-BC-Lazy (accN + m) z bc) (+-assoc (2^ n) accP m) (NonNeg-BC-Lazy-add-sub {m} {suc n} {accN} {2^ n + accP} bc nn))
NonNeg-BC-Lazy-add-sub {m} {n} {accN} {accP} (step2 bc) (NN-step2 nn) = NN-step2 ((subst (λ z → NonNeg-BC-Lazy (accN + m) z bc) (+-assoc (2^ suc n) accP m) (NonNeg-BC-Lazy-add-sub {m} {suc n} {accN} {2^ suc n + accP} bc nn)))

NonNeg-BC-Lazy-sub-add : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy (accN + m) (accP + m) bc → NonNeg-BC-Lazy accN accP bc
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} end (NN-end x) = NN-end {n} {accN} {accP} (m+k≤n+k→m≤n accN accP m x)
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} (step-1 bc) (NN-step-1 nnBC) = NN-step-1 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-sub-add {m} {suc n} {(2^ n) + accN} {accP} bc (subst (λ z → NonNeg-BC-Lazy z (accP + m) bc) (sym (+-assoc (2^ n) accN m)) nnBC))
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} (step0 bc) (NN-step0 nnBC) = NN-step0 (NonNeg-BC-Lazy-sub-add bc nnBC)
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} (step1 bc) (NN-step1 nnBC) = NN-step1 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-sub-add {m} {suc n} {accN} {(2^ n) + accP} bc (subst (λ z → NonNeg-BC-Lazy (accN + m) z bc) (sym (+-assoc (2^ n) accP m)) nnBC))
NonNeg-BC-Lazy-sub-add {m} {n} {accN} {accP} (step2 bc) (NN-step2 nnBC) = NN-step2 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-sub-add {m} {suc n} {accN} {(2^ suc n) + accP} bc ((subst (λ z → NonNeg-BC-Lazy (accN + m) z bc) (sym (+-assoc ((2^ n) + 1 * (2^ n)) accP m)) nnBC)))

-- NonZero-BC-Lazy-sub-add : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonZero-BC-Lazy (accN + m) (accP + m) bc → NonZero-BC-Lazy accN accP bc
-- NonZero-BC-Lazy-sub-add {m} {n} {accN} {accP} end (NZ-end x) = NZ-end (m+k≤n+k→m≤n (suc accN) accP m x)
-- NonZero-BC-Lazy-sub-add {m} {n} {accN} {accP} (step-1 bc) (NZ-step-1 nz) = NZ-step-1 {n} {accN} {accP} {bc} (NonZero-BC-Lazy-sub-add {m} {suc n} {2^ n + accN} {accP} bc (subst (λ z → NonZero-BC-Lazy z (accP + m) bc) (sym (+-assoc (2^ n) accN m)) nz))
-- NonZero-BC-Lazy-sub-add {m} {n} {accN} {accP} (step0 bc) (NZ-step0 nz) = NZ-step0 {n} {accN} {accP} {bc} (NonZero-BC-Lazy-sub-add {m} {suc n} {accN} {accP} bc nz)
-- NonZero-BC-Lazy-sub-add {m} {n} {accN} {accP} (step1 bc) (NZ-step1 nz) = NZ-step1 {n} {accN} {accP} {bc} (NonZero-BC-Lazy-sub-add {m} {suc n} {accN} {(2^ n) + accP} bc (subst (λ z → NonZero-BC-Lazy (accN + m) z bc) (sym (+-assoc (2^ n) accP m)) nz))
-- NonZero-BC-Lazy-sub-add {m} {n} {accN} {accP} (step2 bc) (NZ-step2 nz) = NZ-step2 {n} {accN} {accP} {bc} (NonZero-BC-Lazy-sub-add {m} {suc n} {accN} {(2^ suc n) + accP} bc (subst (λ z → NonZero-BC-Lazy (accN + m) z bc) (sym (+-assoc (2^ suc n) accP m)) nz))

BC-Lazy-to-Nat-accN-comm : {n accN accN' accP : ℕ} (bc : BC-Lazy n) → BC-Lazy-to-Nat-helper (accN + accN') accP bc ≡ BC-Lazy-to-Nat-helper (accN' + accN) accP bc
BC-Lazy-to-Nat-accN-comm {_} {accN} {accN'} _ rewrite +-comm accN accN' = refl

-- NonZero-accN-comm : {n accN accN' accP : ℕ} (bc : BC-Lazy n) → NonZero-BC-Lazy (accN + accN') accP bc ≡ NonZero-BC-Lazy (accN' + accN) accP bc
-- NonZero-accN-comm {_} {accN} {accN'} _ rewrite +-comm accN accN' = refl

-- NonZero-accP-comm : {n accN accP accP' : ℕ} (bc : BC-Lazy n) → NonZero-BC-Lazy accN (accP + accP') bc ≡ NonZero-BC-Lazy accN (accP' + accP) bc
-- NonZero-accP-comm {_} {_} {accP} {accP'} _ rewrite +-comm accP accP' = refl

-- NonZero-accN-comm-app : {n accN accN' accP : ℕ} {bc : BC-Lazy n} → NonZero-BC-Lazy (accN + accN') accP bc → NonZero-BC-Lazy (accN' + accN) accP bc
-- NonZero-accN-comm-app {_} {accN} {accN'} nz rewrite +-comm accN accN' = nz

-- NonZero-accP-comm-app : {n accN accP accP' : ℕ} {bc : BC-Lazy n} → NonZero-BC-Lazy accN (accP + accP') bc → NonZero-BC-Lazy accN (accP' + accP) bc
-- NonZero-accP-comm-app {_} {_} {accP} {accP'} nz rewrite +-comm accP accP' = nz

-- NonNeg-accN-comm : {n accN accN' accP : ℕ} (bc : BC-Lazy n) → NonNeg-BC-Lazy (accN + accN') accP bc ≡ NonNeg-BC-Lazy (accN' + accN) accP bc
-- NonNeg-accN-comm {_} {accN} {accN'} _ rewrite +-comm accN accN' = refl

-- NonNeg-accP-comm : {n accN accP accP' : ℕ} (bc : BC-Lazy n) → NonNeg-BC-Lazy accN (accP + accP') bc ≡ NonNeg-BC-Lazy accN (accP' + accP) bc
-- NonNeg-accP-comm {_} {_} {accP} {accP'} _ rewrite +-comm accP accP' = refl

NonNeg-accN-comm-app : {n accN accN' accP : ℕ} {bc : BC-Lazy n} → NonNeg-BC-Lazy (accN + accN') accP bc → NonNeg-BC-Lazy (accN' + accN) accP bc
NonNeg-accN-comm-app {_} {accN} {accN'} nz rewrite +-comm accN accN' = nz

NonNeg-accP-comm-app : {n accN accP accP' : ℕ} {bc : BC-Lazy n} → NonNeg-BC-Lazy accN (accP + accP') bc → NonNeg-BC-Lazy accN (accP' + accP) bc
NonNeg-accP-comm-app {_} {_} {accP} {accP'} nz rewrite +-comm accP accP' = nz

-- NonZero-BC-Lazy-accN : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonZero-BC-Lazy (accN + m) accP bc → NonZero-BC-Lazy accN accP bc
-- NonZero-BC-Lazy-accN {m} {n} {accN} {accP} end (NZ-end x) = NZ-end (≤-trans (s≤s (n≤n+m m accN)) x)
-- NonZero-BC-Lazy-accN {m} {n} {accN} {accP} (step-1 bc) (NZ-step-1 nz) = NZ-step-1 (NonZero-BC-Lazy-accN {m} {suc n} {2^ n + accN} {accP} bc (subst (λ z → NonZero-BC-Lazy z accP bc) (sym (+-assoc (2^ n) accN m)) nz))
-- NonZero-BC-Lazy-accN {m} {n} {accN} {accP} (step0 bc) (NZ-step0 nz) = NZ-step0 (NonZero-BC-Lazy-accN bc nz)
-- NonZero-BC-Lazy-accN {m} {n} {accN} {accP} (step1 bc) (NZ-step1 nz) = NZ-step1 (NonZero-BC-Lazy-accN bc nz)
-- NonZero-BC-Lazy-accN {m} {n} {accN} {accP} (step2 bc) (NZ-step2 nz) = NZ-step2 (NonZero-BC-Lazy-accN bc nz)

-- NonZero-BC-Lazy-accP : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonZero-BC-Lazy accN accP bc → NonZero-BC-Lazy accN (accP + m) bc
-- NonZero-BC-Lazy-accP {m} {n} {accN} {accP} end (NZ-end x) = NZ-end (≤-trans x (n≤n+m m accP))
-- NonZero-BC-Lazy-accP {m} {n} {accN} {accP} (step-1 bc) (NZ-step-1 nz) = NZ-step-1 (NonZero-BC-Lazy-accP bc nz)
-- NonZero-BC-Lazy-accP {m} {n} {accN} {accP} (step0 bc) (NZ-step0 nz) = NZ-step0 (NonZero-BC-Lazy-accP bc nz)
-- NonZero-BC-Lazy-accP {m} {n} {accN} {accP} (step1 bc) (NZ-step1 nz) = NZ-step1 (subst (λ z → NonZero-BC-Lazy accN z bc) (+-assoc (2^ n) accP m) (NonZero-BC-Lazy-accP {m} {suc n} {accN} {(2^ n) + accP} bc nz))
-- NonZero-BC-Lazy-accP {m} {n} {accN} {accP} (step2 bc) (NZ-step2 nz) = NZ-step2 (subst (λ z → NonZero-BC-Lazy accN z bc) (+-assoc (2^ suc n) accP m) (NonZero-BC-Lazy-accP {m} {suc n} {accN} {2^ suc n + accP} bc nz))

NonNeg-BC-Lazy-accN : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy (accN + m) accP bc → NonNeg-BC-Lazy accN accP bc
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} end (NN-end x) = NN-end {n} {accN} {accP} (≤-trans (n≤n+m m accN) x)
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) = NN-step-1 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-accN {m} {suc n} {(2^ n) + accN} {accP} bc (subst (λ z → NonNeg-BC-Lazy z accP bc) (sym (+-assoc (2^ n) accN m)) nn))
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} (step0 bc) (NN-step0 nn) = NN-step0 {n} {accN} {accP} {bc} (NonNeg-BC-Lazy-accN bc nn)
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} (step1 bc) (NN-step1 nn) = NN-step1 (NonNeg-BC-Lazy-accN bc nn)
NonNeg-BC-Lazy-accN {m} {n} {accN} {accP} (step2 bc) (NN-step2 nn) = NN-step2 (NonNeg-BC-Lazy-accN bc nn)

-- NonNeg-BC-Lazy-accP : {m n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy accN accP bc → NonNeg-BC-Lazy accN (accP + m) bc
-- NonNeg-BC-Lazy-accP {m} {n} {accN} {accP} end (NN-end x) = NN-end (≤-trans x (n≤n+m m accP))
-- NonNeg-BC-Lazy-accP {m} {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) = NN-step-1 (NonNeg-BC-Lazy-accP {m} {suc n} {(2^ n) + accN} {accP} bc nn)
-- NonNeg-BC-Lazy-accP {m} {n} {accN} {accP} (step0 bc) (NN-step0 nn) = NN-step0 (NonNeg-BC-Lazy-accP bc nn)
-- NonNeg-BC-Lazy-accP {m} {n} {accN} {accP} (step1 bc) (NN-step1 nn) = NN-step1 ((subst (λ z → NonNeg-BC-Lazy accN z bc) (+-assoc (2^ n) accP m) (NonNeg-BC-Lazy-accP {m} {suc n} {accN} bc nn)))
-- NonNeg-BC-Lazy-accP {m} {n} {accN} {accP} (step2 bc) (NN-step2 nn) = NN-step2 ((subst (λ z → NonNeg-BC-Lazy accN z bc) (+-assoc (2^ suc n) accP m) (NonNeg-BC-Lazy-accP {m} {suc n} {accN} bc nn)))
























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
basicDecrement-correct' : {n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy (accN + 2^ n) accP bc → BC-Lazy-to-Nat-helper accN accP (basicDecrement bc) ≡ BC-Lazy-to-Nat-helper accN accP bc ∸ 2^ n
basicDecrement-correct' {n} {accN} {accP} end (NN-end x) = sym (∸-+-assoc accP accN (2^ n))
basicDecrement-correct' {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) =
  begin
    BC-Lazy-to-Nat-helper accN accP (basicDecrement (step-1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN accP (basicDecrement bc)
  ≡⟨ basicDecrement-correct' {suc n} {accN} {accP} bc (subst (λ z → NonNeg-BC-Lazy z accP bc) (2^ n + (accN + 2^ n) ≡⟨ +-comm (2^ n) (accN + 2^ n) ⟩ accN + (2^ n) + (2^ n) ≡⟨ (+-assoc accN (2^ n) (2^ n)) ⟩ cong (accN +_) (cong (2^ n +_) (+-comm 0 (2^ n)))) nn) ⟩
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
basicDecrement-correct' {n} {accN} {accP} (step0 bc) (NN-step0 nn) =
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
basicDecrement-correct' {n} {accN} {accP} (step1 bc) (NN-step1 nn) =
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
basicDecrement-correct' {n} {accN} {accP} (step2 bc) (NN-step2 nn) =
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
firstBorrow-correct' : {n accN accP : ℕ} → (bc : BC-Lazy n) → NonNeg-BC-Lazy accN accP bc → BC-Lazy-to-Nat-helper accN accP (firstBorrow bc) ≡ BC-Lazy-to-Nat-helper accN accP bc
firstBorrow-correct' {_} {accN} {accP} end _ = refl
firstBorrow-correct' {n} {accN} {accP} (step-1 bc) (NN-step-1 nn) =
  begin
    BC-Lazy-to-Nat-helper accN accP (firstBorrow (step-1 bc))
  ≡⟨⟩
    BC-Lazy-to-Nat-helper accN (accP + 2^ n) (basicDecrement bc)
  ≡⟨ basicDecrement-correct' {suc n} {accN} {accP + 2^ n} bc (subst (λ z → NonNeg-BC-Lazy z (accP + 2^ n) bc) (2^ n + accN + 2^ n ≡⟨ +-assoc (2^ n) accN (2^ n) ⟩ 2^ n + (accN + 2^ n) ≡⟨ swap-assoc (2^ n) accN (2^ n) ⟩ cong (accN +_) (cong ((2^ n) +_) (+-comm 0 (2^ n)))) (NonNeg-BC-Lazy-add-sub {2^ n} {suc n} {(2^ n) + accN} {accP} bc nn)) ⟩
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
firstBorrow-correct' {_} {accN} {accP} (step0 bc) (NN-step0 nn) = firstBorrow-correct' bc nn
firstBorrow-correct' {n} {accN} {accP} (step1 bc) (NN-step1 nn) rewrite +-comm accP (2^ n) = firstBorrow-correct' bc nn
firstBorrow-correct' {n} {accN} {accP} (step2 bc) (NN-step2 nn) rewrite +-comm accP (2^ suc n) = firstBorrow-correct' bc nn

-- 
-- lazyDecrement: subtract 1 from the ℕ-representation.
lazyDecrement-correct : (bc : BC-Lazy 0) → NonNeg-BC-Lazy 1 0 bc → BC-Lazy-to-Nat-helper 0 0 (lazyDecrement bc) ≡ pred (BC-Lazy-to-Nat-helper 0 0 bc)
lazyDecrement-correct (step-1 bc) (NN-step-1 nn) =
  begin
    BC-Lazy-to-Nat-helper 0 0 (basicDecrement bc)
  ≡⟨ basicDecrement-correct' {1} {0} {0} bc nn ⟩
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
  ≡⟨ basicDecrement-correct' {1} {0} {1} bc (NonNeg-BC-Lazy-add-sub {1} {1} {1} {0} bc nn) ⟩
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
  ≡⟨ firstBorrow-correct' {1} {0} {0} bc (NonNeg-BC-Lazy-sub-add {1} {1} {0} {0} bc nn) ⟩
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
  ≡⟨ firstBorrow-correct' {1} {0} {1} bc (NonNeg-BC-Lazy-sub-add {1} {1} {0} {1} bc nn) ⟩
    BC-Lazy-to-Nat-helper 0 1 bc
  ≡⟨ cong pred (BC-Lazy-to-Nat-helper-accP {1} {1} {0} {1} {bc} (NonNeg-BC-Lazy-sub-add {1} {1} {0} {1} bc nn)) ⟩
    pred (BC-Lazy-to-Nat-helper 0 2 bc)
  ≡⟨⟩
    pred (BC-Lazy-to-Nat-helper 0 0 (step2 bc))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning






-- 
-- In the next section we construct function graphs for each operation.
-- 

data BC-Lazy-basicIncrement {n : ℕ} : (bc bc' : BC-Lazy n) → Set where
  basinc-end : BC-Lazy-basicIncrement end (step1 end)
  basinc-step-1 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicIncrement (step-1 bc) (step0 bc)
  basinc-step0 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicIncrement (step0 bc) (step1 bc)
  basinc-step1 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicIncrement (step1 bc) (step2 bc)
  basinc-step2 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicIncrement bc (basicIncrement bc) → BC-Lazy-basicIncrement (step2 bc) (step1 (basicIncrement bc))

data BC-Lazy-firstTwoIncrement {n : ℕ} : (bc bc' : BC-Lazy n) → Set where
  inc-2-end : BC-Lazy-firstTwoIncrement end end
  inc-2-step-1 : {bc : BC-Lazy (suc n)} → BC-Lazy-firstTwoIncrement bc (firstTwoIncrement bc) → BC-Lazy-firstTwoIncrement (step-1 bc) (step-1 (firstTwoIncrement bc))
  inc-2-step0 : {bc : BC-Lazy (suc n)} → BC-Lazy-firstTwoIncrement bc (firstTwoIncrement bc) → BC-Lazy-firstTwoIncrement (step0 bc) (step0 (firstTwoIncrement bc))
  inc-2-step1 : {bc : BC-Lazy (suc n)} → BC-Lazy-firstTwoIncrement bc (firstTwoIncrement bc) → BC-Lazy-firstTwoIncrement (step1 bc) (step1 (firstTwoIncrement bc))
  inc-2-step2 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicIncrement bc (basicIncrement bc) → BC-Lazy-firstTwoIncrement (step2 bc) (step0 (basicIncrement bc))

data BC-Lazy-basicDecrement {n : ℕ} : (bc bc' : BC-Lazy n) → Set where
  basdecr-end : BC-Lazy-basicDecrement end (step-1 end)
  basdecr-step-1 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicDecrement bc (basicDecrement bc) → BC-Lazy-basicDecrement (step-1 bc) (step0 (basicDecrement bc))
  basdecr-step0 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicDecrement (step0 bc) (step-1 bc)
  basdecr-step1 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicDecrement (step1 bc) (step0 bc)
  basdecr-step2 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicDecrement (step2 bc) (step1 bc)

data BC-Lazy-firstBorrow {n : ℕ} : (bc bc' : BC-Lazy n) → Set where
  fb-end : BC-Lazy-firstBorrow end end
  fb-step-1 : {bc : BC-Lazy (suc n)} → BC-Lazy-basicDecrement bc (basicDecrement bc) → BC-Lazy-firstBorrow (step-1 bc) (step1 (basicDecrement bc))
  fb-step0 : {bc : BC-Lazy (suc n)} → BC-Lazy-firstBorrow bc (firstBorrow bc) → BC-Lazy-firstBorrow (step0 bc) (step0 (firstBorrow bc))
  fb-step1 : {bc : BC-Lazy (suc n)} → BC-Lazy-firstBorrow bc (firstBorrow bc) → BC-Lazy-firstBorrow (step1 bc) (step1 (firstBorrow bc))
  fb-step2 : {bc : BC-Lazy (suc n)} → BC-Lazy-firstBorrow bc (firstBorrow bc) → BC-Lazy-firstBorrow (step2 bc) (step2 (firstBorrow bc))

data BC-Lazy-Step : (bc bc' : BC-Lazy 0) → Set where
  inc-end : BC-Lazy-Step end (step1 end)
  inc-step-1 : {bc : BC-Lazy 1} → BC-Lazy-firstTwoIncrement bc (firstTwoIncrement bc) → BC-Lazy-Step (step-1 bc) (step0 (firstTwoIncrement bc))
  inc-step0 : {bc : BC-Lazy 1} → BC-Lazy-firstTwoIncrement bc (firstTwoIncrement bc) → BC-Lazy-Step (step0 bc) (step1 (firstTwoIncrement bc))
  inc-step1 : {bc : BC-Lazy 1} → BC-Lazy-basicIncrement bc (basicIncrement bc) → BC-Lazy-Step (step1 bc) (step0 (basicIncrement bc))
  inc-step2 : {bc : BC-Lazy 1} → BC-Lazy-basicIncrement bc (basicIncrement bc) → BC-Lazy-Step (step2 bc) (step1 (basicIncrement bc))
  decr-end : BC-Lazy-Step end (step-1 end)
  decr-step-1 : {bc : BC-Lazy 1} → BC-Lazy-basicDecrement bc (basicDecrement bc) → BC-Lazy-Step (step-1 bc) (step0 (basicDecrement bc))
  decr-step0 : {bc : BC-Lazy 1} → BC-Lazy-basicDecrement bc (basicDecrement bc) → BC-Lazy-Step (step0 bc) (step1 (basicDecrement bc))
  decr-step1 : {bc : BC-Lazy 1} → BC-Lazy-firstBorrow bc (firstBorrow bc) → BC-Lazy-Step (step1 bc) (step0 (firstBorrow bc))
  decr-step2 : {bc : BC-Lazy 1} → BC-Lazy-firstBorrow bc (firstBorrow bc) → BC-Lazy-Step (step2 bc) (step1 (firstBorrow bc))

length-helper : {n : ℕ} → (bc : BC-Lazy n) → ℕ
length-helper end = 0
length-helper (step-1 bc) = suc (length-helper bc)
length-helper (step0 bc) = suc (length-helper bc)
length-helper (step1 bc) = suc (length-helper bc)
length-helper (step2 bc) = suc (length-helper bc)

length : BC-Lazy 0 → ℕ
length bc = length-helper bc

cost-BC-Lazy-basicDecrement : {n : ℕ} → {bc bc' : BC-Lazy n} → BC-Lazy-basicDecrement bc bc' → ℕ
cost-BC-Lazy-basicDecrement basdecr-end = 1
cost-BC-Lazy-basicDecrement (basdecr-step-1 f) = suc (cost-BC-Lazy-basicDecrement f)
cost-BC-Lazy-basicDecrement basdecr-step0 = 1
cost-BC-Lazy-basicDecrement basdecr-step1 = 1
cost-BC-Lazy-basicDecrement basdecr-step2 = 1

cost-BC-Lazy-firstBorrow : {n : ℕ} → {bc bc' : BC-Lazy n} → BC-Lazy-firstBorrow bc bc' → ℕ
cost-BC-Lazy-firstBorrow fb-end = 0
cost-BC-Lazy-firstBorrow (fb-step-1 f) = suc (cost-BC-Lazy-basicDecrement f)
cost-BC-Lazy-firstBorrow (fb-step0 f) = cost-BC-Lazy-firstBorrow f
cost-BC-Lazy-firstBorrow (fb-step1 f) = cost-BC-Lazy-firstBorrow f
cost-BC-Lazy-firstBorrow (fb-step2 f) = cost-BC-Lazy-firstBorrow f

cost-BC-Lazy-basicIncrement : {n : ℕ} → {bc bc' : BC-Lazy n} → BC-Lazy-basicIncrement bc bc' → ℕ
cost-BC-Lazy-basicIncrement basinc-end = 1
cost-BC-Lazy-basicIncrement basinc-step-1 = 1
cost-BC-Lazy-basicIncrement basinc-step0 = 1
cost-BC-Lazy-basicIncrement basinc-step1 = 1
cost-BC-Lazy-basicIncrement (basinc-step2 f) = suc (cost-BC-Lazy-basicIncrement f)

cost-BC-Lazy-firstTwoIncrement : {n : ℕ} → {bc bc' : BC-Lazy n} → BC-Lazy-firstTwoIncrement bc bc' → ℕ
cost-BC-Lazy-firstTwoIncrement inc-2-end = 0
cost-BC-Lazy-firstTwoIncrement (inc-2-step-1 f) = cost-BC-Lazy-firstTwoIncrement f
cost-BC-Lazy-firstTwoIncrement (inc-2-step0 f) = cost-BC-Lazy-firstTwoIncrement f
cost-BC-Lazy-firstTwoIncrement (inc-2-step1 f) = cost-BC-Lazy-firstTwoIncrement f
cost-BC-Lazy-firstTwoIncrement (inc-2-step2 f) = cost-BC-Lazy-basicIncrement f

cost-BC-Lazy-Step : {bc bc' : BC-Lazy 0} → BC-Lazy-Step bc bc' → ℕ
cost-BC-Lazy-Step inc-end = 1
cost-BC-Lazy-Step (inc-step-1 f) = suc (cost-BC-Lazy-firstTwoIncrement f)
cost-BC-Lazy-Step (inc-step0 f) = suc (cost-BC-Lazy-firstTwoIncrement f)
cost-BC-Lazy-Step (inc-step1 f) = suc (cost-BC-Lazy-basicIncrement f)
cost-BC-Lazy-Step (inc-step2 f) = suc (cost-BC-Lazy-basicIncrement f)
cost-BC-Lazy-Step decr-end = 1
cost-BC-Lazy-Step (decr-step-1 f) = suc (cost-BC-Lazy-basicDecrement f)
cost-BC-Lazy-Step (decr-step0 f) = suc (cost-BC-Lazy-basicDecrement f)
cost-BC-Lazy-Step (decr-step1 f) = suc (cost-BC-Lazy-firstBorrow f)
cost-BC-Lazy-Step (decr-step2 f) = suc (cost-BC-Lazy-firstBorrow f)

-- We define credits for lazy-counter operations as two times the number of `-1`s and `2`s.
credit[_] : {n : ℕ} → (bc : BC-Lazy n) → ℕ
credit[ end ] = 0
credit[ step-1 bc ] = 2+ credit[ bc ]
credit[ step0 bc ] = credit[ bc ]
credit[ step1 bc ] = credit[ bc ]
credit[ step2 bc ] = 2+ credit[ bc ]

amortized-cost-BC-Lazy-Step : {bc bc' : BC-Lazy 0} → BC-Lazy-Step bc bc' → ℕ
amortized-cost-BC-Lazy-Step {bc} {bc'} f = cost-BC-Lazy-Step f + credit[ bc' ] ∸ credit[ bc ]

cost-BC-Lazy-basicIncrement-bound : {n : ℕ} {bc bc' : BC-Lazy n} → (step : BC-Lazy-basicIncrement bc bc') → cost-BC-Lazy-basicIncrement step ≤ suc (length-helper bc)
cost-BC-Lazy-basicIncrement-bound basinc-end = s≤s z≤n
cost-BC-Lazy-basicIncrement-bound basinc-step-1 = s≤s z≤n
cost-BC-Lazy-basicIncrement-bound basinc-step0 = s≤s z≤n
cost-BC-Lazy-basicIncrement-bound basinc-step1 = s≤s z≤n
cost-BC-Lazy-basicIncrement-bound (basinc-step2 step) = s≤s (cost-BC-Lazy-basicIncrement-bound step)

cost-BC-Lazy-firstTwoIncrement-bound : {n : ℕ} {bc bc' : BC-Lazy n} → (step : BC-Lazy-firstTwoIncrement bc bc') → cost-BC-Lazy-firstTwoIncrement step ≤ length-helper bc
cost-BC-Lazy-firstTwoIncrement-bound {n} {end} {end} inc-2-end = z≤n
cost-BC-Lazy-firstTwoIncrement-bound {n} {step-1 bc} {step-1 bc'} (inc-2-step-1 step) = ≤-trans (cost-BC-Lazy-firstTwoIncrement-bound {suc n} {bc} {bc'} step) (n≤1+n (length-helper bc))
cost-BC-Lazy-firstTwoIncrement-bound {n} {step0 bc} {step0 bc'} (inc-2-step0 step) = ≤-trans (cost-BC-Lazy-firstTwoIncrement-bound {suc n} {bc} {bc'} step) (n≤1+n (length-helper bc))
cost-BC-Lazy-firstTwoIncrement-bound {n} {step1 bc} {step1 bc'} (inc-2-step1 step) = ≤-trans (cost-BC-Lazy-firstTwoIncrement-bound {suc n} {bc} {bc'} step) (n≤1+n (length-helper bc))
cost-BC-Lazy-firstTwoIncrement-bound {n} {step2 bc} {step0 bc'} (inc-2-step2 step) = cost-BC-Lazy-basicIncrement-bound step



lemma-2 : {n : ℕ} (bc : BC-Lazy n) → credit[ basicIncrement bc ] ≤ 2+ credit[ bc ]
lemma-2 end = z≤n
lemma-2 (step-1 bc) = n≤m+n 4 credit[ basicIncrement (step-1 bc) ]
lemma-2 (step0 bc) = n≤m+n 2 credit[ basicIncrement (step0 bc) ]
lemma-2 (step1 bc) = n≤n credit[ basicIncrement (step1 bc) ]
lemma-2 (step2 bc) = ≤-trans (lemma-2 bc) (n≤m+n 2 (2+ credit[ bc ]))

lemma-1 : {n : ℕ} (bc : BC-Lazy n) → credit[ firstTwoIncrement bc ] ≤ credit[ bc ]
lemma-1 end = z≤n
lemma-1 (step-1 bc) = s≤s (s≤s (lemma-1 bc))
lemma-1 (step0 bc) = lemma-1 bc
lemma-1 (step1 bc) = lemma-1 bc
lemma-1 (step2 bc) = lemma-2 bc

lemma-3 : (m n k : ℕ) → n ≤ k → m + n ∸ k ≤ m
lemma-3 m 0 k z≤n =
  begin
    m + zero ∸ k
  ≡⟨ cong (_∸ k) (+-comm m 0) ⟩
    m ∸ k
  ≤⟨ m∸n≤m m k ⟩
    m
  ∎
  where open Data.Nat.Properties.≤-Reasoning
lemma-3 m (suc n) (suc k) (s≤s H) =
  begin
    m + suc n ∸ suc k
  ≡⟨ cong (_∸ suc k) (+-suc m n) ⟩
    suc m + n ∸ suc k
  ≤⟨ lemma-3 m n k H ⟩
    m
  ∎
  where open Data.Nat.Properties.≤-Reasoning

lemma-5 : {n : ℕ} {bc bc' : BC-Lazy n} (step : BC-Lazy-basicIncrement bc bc') → cost-BC-Lazy-basicIncrement step ≤ suc (length-helper bc)
lemma-5 basinc-end = s≤s z≤n
lemma-5 basinc-step-1 = s≤s z≤n
lemma-5 basinc-step0 = s≤s z≤n
lemma-5 basinc-step1 = s≤s z≤n
lemma-5 (basinc-step2 step) = s≤s (lemma-5 step)

-- lemma-4 : {n : ℕ} {bc bc' : BC-Lazy n} (step : BC-Lazy-firstTwoIncrement bc bc') → cost-BC-Lazy-firstTwoIncrement step ≤ 4
-- lemma-4 {n} {end} {end} inc-2-end = z≤n
-- lemma-4 {n} {step-1 bc} {step-1 bc'} (inc-2-step-1 step) = lemma-4 step
-- lemma-4 {n} {step0 bc} {step0 bc'} (inc-2-step0 step) = lemma-4 step
-- lemma-4 {n} {step1 bc} {step1 bc'} (inc-2-step1 step) = lemma-4 step
-- lemma-4 {n} {step2 bc} {step0 bc'} (inc-2-step2 step) = {!   !}

repeat : {n : ℕ} → (m : ℕ) → (f : BC-Lazy n → BC-Lazy n) → (bc : BC-Lazy n) → BC-Lazy n
repeat zero f bc = bc
repeat (suc m) f bc = repeat m f (f bc)

-- data List (A : Set) : Set where
--   nil : List A
--   cons : A → List A → List A

-- apply : List (BC-Lazy 0 → BC-Lazy 0) → BC-Lazy 0 → BC-Lazy 0
-- apply nil bc = bc
-- apply (cons f fs) bc = apply fs (f bc)

data CounterOpset : Set where
  nil : CounterOpset
  inc : CounterOpset → CounterOpset
  decr : CounterOpset → CounterOpset

apply : CounterOpset → (bc : BC-Lazy 0) → BC-Lazy 0
apply nil bc = bc
apply (inc ops) bc = apply ops (lazyIncrement bc)
apply (decr ops) bc = apply ops (lazyDecrement bc)

lemma-6 : {bc bc' : BC-Lazy 0} → (bc'' : BC-Lazy 1) → BC-Lazy-Step bc bc' → bc' ≡ step2 bc'' → ⊥
lemma-6 bc'' inc-end ()
lemma-6 bc'' (inc-step-1 x) ()
lemma-6 bc'' (inc-step0 x) ()
lemma-6 bc'' (inc-step1 x) ()
lemma-6 bc'' (inc-step2 x) ()
lemma-6 bc'' decr-end ()
lemma-6 bc'' (decr-step-1 x) ()
lemma-6 bc'' (decr-step0 x) ()
lemma-6 bc'' (decr-step1 x) ()
lemma-6 bc'' (decr-step2 x) ()

lemma-7 : {bc bc' : BC-Lazy 0} → (bc'' : BC-Lazy 1) → NonZero-BC-Lazy 0 0 bc → BC-Lazy-Step bc bc' → bc' ≡ step-1 bc'' → ⊥
lemma-7 bc'' (NZ-end x) inc-end ()
lemma-7 bc'' (NZ-step-1 nz) (inc-step-1 x) ()
lemma-7 bc'' (NZ-step-1 nz) (decr-step-1 x) ()
lemma-7 bc'' (NZ-step0 nz) (inc-step0 x) ()
lemma-7 bc'' (NZ-step0 nz) (decr-step0 x) ()
lemma-7 bc'' (NZ-step1 nz) (inc-step1 x) ()
lemma-7 bc'' (NZ-step1 nz) (decr-step1 x) ()
lemma-7 bc'' (NZ-step2 nz) (inc-step2 x) ()
lemma-7 bc'' (NZ-step2 nz) (decr-step2 x) ()


-- amortized-cost-BC-Lazy-Step-bound : (ops : CounterOpset) → (step : BC-Lazy-Step end (apply ops end)) → amortized-cost-BC-Lazy-Step step ≤ 4
-- amortized-cost-BC-Lazy-Step-bound ops step = {!   !}

-- amortized-cost-BC-Lazy-Step-const : {bc bc' : BC-Lazy 0} → (step : BC-Lazy-Step bc bc') → amortized-cost-BC-Lazy-Step step ≡ 1
-- amortized-cost-BC-Lazy-Step-const {end} {step-1 end} decr-end =
--   begin
--     amortized-cost-BC-Lazy-Step decr-end
--   ≡⟨⟩
--     cost-BC-Lazy-Step decr-end + credit[_] {0} (step-1 end) ∸ credit[_] {0} end
--   ≡⟨⟩
--     1 + credit[_] {0} (step-1 end) ∸ credit[_] {0} end
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {end} {step1 end} inc-end =
--   begin
--     amortized-cost-BC-Lazy-Step inc-end
--   ≡⟨⟩
--     cost-BC-Lazy-Step inc-end + credit[_] {0} (step1 end) ∸ credit[_] {0} end
--   ≡⟨⟩
--     1 + credit[_] {0} (step1 end) ∸ credit[_] {0} end
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {step-1 bc} {step0 bc'} (inc-step-1 f) =
--   begin
--     amortized-cost-BC-Lazy-Step (inc-step-1 f)
--   ≡⟨⟩
--     cost-BC-Lazy-Step (inc-step-1 f) + credit[ step0 bc' ] ∸ credit[ step-1 bc ]
--   ≡⟨⟩
--     suc (cost-BC-Lazy-firstTwoIncrement f) + credit[ step0 bc' ] ∸ credit[ step-1 bc ]
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {step-1 bc} {step0 bc'} (decr-step-1 f) =
--   begin
--     amortized-cost-BC-Lazy-Step (decr-step-1 f)
--   ≡⟨⟩
--     cost-BC-Lazy-Step (decr-step-1 f) + credit[ step0 bc' ] ∸ credit[ step-1 bc ]
--   ≡⟨⟩
--     suc (cost-BC-Lazy-basicDecrement f) + credit[ step0 bc' ] ∸ credit[ step-1 bc ]
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {step0 bc} {step1 bc'} (inc-step0 f) =
--   begin
--     amortized-cost-BC-Lazy-Step (inc-step0 f)
--   ≡⟨⟩
--     cost-BC-Lazy-Step (inc-step0 f) + credit[ step1 bc' ] ∸ credit[ step0 bc ]
--   ≡⟨⟩
--     suc (cost-BC-Lazy-firstTwoIncrement f) + credit[ step1 bc' ] ∸ credit[ step0 bc ]
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {step0 bc} {step1 bc'} (decr-step0 f) =
--   begin
--     amortized-cost-BC-Lazy-Step (decr-step0 f)
--   ≡⟨⟩
--     cost-BC-Lazy-Step (decr-step0 f) + credit[ step1 bc' ] ∸ credit[ step0 bc ]
--   ≡⟨⟩
--     suc (cost-BC-Lazy-basicDecrement f) + credit[ step1 bc' ] ∸ credit[ step0 bc ]
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {step1 bc} {step0 bc'} (inc-step1 f) =
--   begin
--     amortized-cost-BC-Lazy-Step (inc-step1 f)
--   ≡⟨⟩
--     cost-BC-Lazy-Step (inc-step1 f) + credit[ step0 bc' ] ∸ credit[ step1 bc ]
--   ≡⟨⟩
--     suc (cost-BC-Lazy-basicIncrement f) + credit[ step0 bc' ] ∸ credit[ step1 bc ]
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {step1 bc} {step0 bc'} (decr-step1 f) =
--   begin
--     amortized-cost-BC-Lazy-Step (decr-step1 f)
--   ≡⟨⟩
--     cost-BC-Lazy-Step (decr-step1 f) + credit[ step0 bc' ] ∸ credit[ step1 bc ]
--   ≡⟨⟩
--     suc (cost-BC-Lazy-firstBorrow f) + credit[ step0 bc' ] ∸ credit[ step1 bc ]
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {step2 bc} {step1 bc'} (inc-step2 f) =
--   begin
--     amortized-cost-BC-Lazy-Step (inc-step2 f)
--   ≡⟨⟩
--     cost-BC-Lazy-Step (inc-step2 f) + credit[ step1 bc' ] ∸ credit[ step2 bc ]
--   ≡⟨⟩
--     suc (cost-BC-Lazy-basicIncrement f) + credit[ step1 bc' ] ∸ credit[ step2 bc ]
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- amortized-cost-BC-Lazy-Step-const {step2 bc} {step1 bc'} (decr-step2 f) =
--   begin
--     amortized-cost-BC-Lazy-Step (decr-step2 f)
--   ≡⟨⟩
--     cost-BC-Lazy-Step (decr-step2 f) + credit[ step1 bc' ] ∸ credit[ step2 bc ]
--   ≡⟨⟩
--     suc (cost-BC-Lazy-firstBorrow f) + credit[ step1 bc' ] ∸ credit[ step2 bc ]
--   ≡⟨ {!   !} ⟩
--     1
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- Cost-function for RCons. If we are at an empty position (which
-- could be the end), we simply insert the tree at the current
-- position at cost 1. Otherwise, we merge the inserted tree with
-- the tree (cost 1) at the current position and attempt inserting
-- at the next position.
-- cost-rcons : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} → RCons b b' t ral ral' → ℕ
-- cost-rcons rcons-end = 1
-- cost-rcons rcons-zero = 1
-- cost-rcons (rcons-one g) = 1 + cost-rcons g

-- credit-rcons : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
-- credit-rcons Nil = 0
-- credit-rcons (Cons₁ _ ral) = 1 + credit-rcons ral
-- credit-rcons (Cons₀ ral) = credit-rcons ral

-- amortized-cost-RCons : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
--   (g : RCons b b' t ral ral') → ℕ
-- amortized-cost-RCons {_} {_} {_} {_} {_} {ral} {ral'} g = cost-rcons g + credit-rcons ral' ∸ credit-rcons ral

-- amortized-cost-RCons-const : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
--   (g : RCons b b' t ral ral') → cost-rcons g + credit-rcons ral' ≡ 2 + credit-rcons ral
-- amortized-cost-RCons-const rcons-end = refl
-- amortized-cost-RCons-const rcons-zero = refl
-- amortized-cost-RCons-const (rcons-one {b} {t} {t'} {ral} g) = begin
--     cost-rcons (rcons-one g) + credit-rcons (Cons₀ (consT (Node t t') ral))
--   ≡⟨⟩
--     1 + cost-rcons g + credit-rcons (consT (Node t t') ral)
--   ≡⟨ +-assoc 1 (cost-rcons g) (credit-rcons (consT (Node t t') ral)) ⟩
--     1 + (cost-rcons g + credit-rcons (consT (Node t t') ral))
--   ≡⟨ cong suc (amortized-cost-RCons-const g) ⟩
--     1 + (2 + credit-rcons ral)
--   ≡⟨⟩
--     2 + credit-rcons (Cons₁ t ral)
--   ∎
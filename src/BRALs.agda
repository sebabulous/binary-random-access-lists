open import Data.Nat
open import Data.Maybe
open import Data.Nat.DivMod
open import Data.Unit using (⊤)
open import Data.Empty using (⊥ ; ⊥-elim)
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; trans ; sym; subst)
open import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Agda.Builtin.Nat using (mod-helper ; div-helper)
open import Bitvectors renaming (len to blength)
import Tree as T
open import Tree using (Tree ; Node ; Leaf ; Path ; Here ; Left ; Right)
open import Pow2
open import Data.Product
open import Data.Sum




data RAL A : ℕ → Bin → Set where
  Nil : {n : ℕ} → RAL A n End
  Cons₁ : {n : ℕ} {b : Bin} → Tree A n → RAL A (suc n) b → RAL A n (One b)
  Cons₀ : {n : ℕ} {b : Bin} → RAL A (suc n) b → RAL A n (Zero b)

length : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
length Nil = zero
length (Cons₁ t ral) = T.len t + length ral
length (Cons₀ ral) = length ral

data Pos n : Bin → Set where
  Here : {b : Bin} → Path n → Pos n (One b)
  There₀ : {b : Bin} → Pos (suc n) b → Pos n (Zero b)
  There₁ : {b : Bin} → Pos (suc n) b → Pos n (One b)

-- Lookup the element at a specific position
lookup : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → Pos n b → A
lookup (Cons₁ t ral) (Here p) = T.lookup t p
lookup (Cons₁ t ral) (There₁ pos) = lookup ral pos
lookup (Cons₀ ral) (There₀ pos) = lookup ral pos

-- Insert a tree into the RAL
consT : {n : ℕ} {A : Set} {b : Bin} → Tree A n → RAL A n b → RAL A n (bsucc b)
consT t Nil = Cons₁ t Nil
consT t (Cons₀ ral) = Cons₁ t ral
consT t (Cons₁ t' ral) = Cons₀ (consT (Node t t') ral)

-- Insert an element into the RAL
cons : {A : Set} {b : Bin} → A → RAL A 0 b → RAL A 0 (bsucc b)
cons x ral = consT (Leaf x) ral

data RCons {n : ℕ} {A : Set} : {b b' : Bin} → Tree A n → RAL A n b → RAL A n b' → Set where
  rcons-end : {t : Tree A n} →
    RCons t Nil (Cons₁ t Nil)
  rcons-zero : {b : Bin} {t : Tree A n} {ral : RAL A (suc n) b} →
    RCons t (Cons₀ ral) (Cons₁ t ral)
  rcons-one : {b : Bin} {t : Tree A n} {t' : Tree A n} {ral : RAL A (suc n) b} →
    RCons (Node t t') ral (consT (Node t t') ral) → RCons t (Cons₁ t' ral) (Cons₀ (consT (Node t t') ral))

rcons-correct : {A : Set} {n : ℕ} {b : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n (bsucc b)} → RCons t ral ral' → consT t ral ≡ ral'
rcons-correct rcons-end = refl
rcons-correct rcons-zero = refl
rcons-correct (rcons-one x) = refl

cons-correct : {A : Set} {b : Bin} {x : A} {ral : RAL A 0 b} {ral' : RAL A 0 (bsucc b)} → RCons (Leaf x) ral ral' → cons x ral ≡ ral'
cons-correct rcons-end = refl
cons-correct rcons-zero = refl
cons-correct (rcons-one rcons) = refl

-- Cost-function for RCons. If we are at an empty position (which
-- could be the end), we simply insert the tree at the current
-- position at cost 1. Otherwise, we merge the inserted tree with
-- the tree (cost 1) at the current position and attempt inserting
-- at the next position.
cost-rcons : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} → RCons t ral ral' → ℕ
cost-rcons rcons-end = 1
cost-rcons rcons-zero = 1
cost-rcons (rcons-one g) = 1 + cost-rcons g

credit-rcons : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
credit-rcons Nil = 0
credit-rcons (Cons₁ _ ral) = 1 + credit-rcons ral
credit-rcons (Cons₀ ral) = credit-rcons ral



amortized-cost-RCons : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') → ℕ
amortized-cost-RCons {_} {_} {_} {_} {_} {ral} {ral'} g = cost-rcons g + credit-rcons ral' ∸ credit-rcons ral

credit-rcons≡credit-bsucc : {n : ℕ} {A : Set} {b : Bin} (ral : RAL A n b) → credit-rcons ral ≡ bsucc-credit b
credit-rcons≡credit-bsucc Nil = refl
credit-rcons≡credit-bsucc (Cons₁ x ral) = cong suc (credit-rcons≡credit-bsucc ral)
credit-rcons≡credit-bsucc (Cons₀ ral) = credit-rcons≡credit-bsucc ral

lemma-36 :
  {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') →
  (g' : BSucc b b') →
  cost-rcons g ≡ bsucc-cost g'
lemma-36 {n} {A} {End} {One b'} {t} {ral} {ral'} rcons-end bsucc-end = refl
lemma-36 {n} {A} {Zero b} {One b'} {t} {ral} {ral'} rcons-zero bsucc-zero = refl
lemma-36 {n} {A} {One b} {Zero b'} {t} {Cons₁ t' ral} {Cons₀ ral'} (rcons-one g) (bsucc-one g') = cong suc (lemma-36 {suc n} {A} {b} {bsucc b} {Node t t'} {ral} g g')

amortized-cost-BSucc-≡-amortized-cost-RCons :
  {n : ℕ} {A : Set} {b b' : Bin}
  {t : Tree A n}
  {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') → (g' : BSucc b b') →
  (amortized-cost-RCons {n} {A} {b} {b'} {t} {ral} {ral'} g) ≡ (bsucc-amortized-cost g')
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {End} {One End} {t} {Nil} {Cons₁ t Nil} rcons-end bsucc-end = refl
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {Zero b} {One b} {t} {Cons₀ ral} {Cons₁ t ral} rcons-zero bsucc-zero =
  begin
    amortized-cost-RCons {n} {A} {Zero b} {One b} {t} {Cons₀ ral} {Cons₁ t ral} rcons-zero
  ≡⟨⟩
    2 + credit-rcons ral ∸ credit-rcons ral
  ≡⟨ +-∸-assoc 2 {credit-rcons ral} {credit-rcons ral} (≡⇒≤ refl) ⟩
    2 + (credit-rcons ral ∸ credit-rcons ral)
  ≡⟨ cong (λ z → 2 + (z ∸ z)) (credit-rcons≡credit-bsucc ral) ⟩
    2 + (bsucc-credit b ∸ bsucc-credit b)
  ≡⟨ sym (+-∸-assoc 2 {bsucc-credit b} {bsucc-credit b} (≡⇒≤ refl)) ⟩
    2 + bsucc-credit b ∸ bsucc-credit b
  ≡⟨⟩
    bsucc-amortized-cost {Zero b} {One b} bsucc-zero
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {One b} {Zero b'} {t} {Cons₁ t' ral} {Cons₀ ral'} (rcons-one g) (bsucc-one g') =
  begin
    amortized-cost-RCons (rcons-one {n} {A} {b} {t} g)
  ≡⟨⟩
    1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + credit-rcons ral)
  ≡⟨ cong (λ z →  1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + z)) (credit-rcons≡credit-bsucc ral) ⟩
    1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + bsucc-credit b)
  ≡⟨ cong (λ z → 1 + z + credit-rcons (consT (Node t t') ral) ∸ (1 + bsucc-credit b)) (lemma-36 {suc n} {A} {b} {bsucc b} g g') ⟩
    1 + bsucc-cost g' + credit-rcons (consT (Node t t') ral) ∸ (1 + bsucc-credit b)
  ≡⟨ cong (λ z → 1 +  bsucc-cost g' + z ∸ (1 + bsucc-credit b)) (credit-rcons≡credit-bsucc (consT (Node t t') ral)) ⟩
    1 + bsucc-cost g' + bsucc-credit (bsucc b) ∸ (1 + bsucc-credit b)
  ≡⟨⟩
    bsucc-amortized-cost (bsucc-one {b} g')
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning


amortized-cost-RCons-const : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') → cost-rcons g + credit-rcons ral' ≡ 2 + credit-rcons ral
amortized-cost-RCons-const rcons-end = refl
amortized-cost-RCons-const rcons-zero = refl
amortized-cost-RCons-const (rcons-one {b} {t} {t'} {ral} g) = begin
    cost-rcons (rcons-one g) + credit-rcons (Cons₀ (consT (Node t t') ral))
  ≡⟨⟩
    1 + cost-rcons g + credit-rcons (consT (Node t t') ral)
  ≡⟨ +-assoc 1 (cost-rcons g) (credit-rcons (consT (Node t t') ral)) ⟩
    1 + (cost-rcons g + credit-rcons (consT (Node t t') ral))
  ≡⟨ cong suc (amortized-cost-RCons-const g) ⟩
    1 + (2 + credit-rcons ral)
  ≡⟨⟩
    2 + credit-rcons (Cons₁ t ral)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning


cost-cons-≡-cost-bsucc : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons t ral ral') → (g' : BSucc b b') → cost-rcons g ≡ bsucc-cost g'
cost-cons-≡-cost-bsucc rcons-end bsucc-end = refl
cost-cons-≡-cost-bsucc rcons-zero bsucc-zero = refl
cost-cons-≡-cost-bsucc {n} {A} {b} {b'} {t} {ral} {ral'} (rcons-one x) (bsucc-one y) =
  cong suc (cost-cons-≡-cost-bsucc x y)


joinT : {n : ℕ} {b b' : Bin} {A : Set} →
  RAL A n b →
  RAL A (n + blength b) b' →
  RAL A n (b ++ b')
joinT {n} {b} {b'} {A} Nil ral' = subst (λ z → RAL A z b') (n+0≡n n) ral'
joinT {n} {One b} {b'} {A} (Cons₁ t ral) ral' =
  Cons₁ t (joinT {suc n} {b} {b'} {A} ral (subst (λ z → RAL A z b') (+-suc n (blength b)) ral'))
joinT {n} {Zero b} {b'} {A} (Cons₀ ral) ral' = Cons₀ (joinT ral (subst (λ z → RAL A z b') (+-suc n (blength b)) ral'))

helper-40 : {n : ℕ} → n + 2+ (n + zero) ≡ (suc n) * 2
helper-40 {zero} = refl
helper-40 {suc n} = cong suc (subst (λ z → z ≡ 2+ (suc (n * 2))) (sym (+-suc (n) (2+ (n + zero)))) (cong suc (subst (λ z → z ≡ 2+ (n * 2)) (sym (+-suc (n) (suc (n + zero)))) (cong suc (subst (λ z → z ≡ suc (n * 2)) (sym (+-suc (n) (n + zero))) (cong suc (
  subst (λ z → n + (n + 0) ≡ z) (sym (*-comm n 2)) refl)))))))

helper-41 : (n : ℕ) → (n + 2+ (n + zero)) % 2 ≡ 0
helper-41 n = subst (λ z → z % 2 ≡ 0) (sym (helper-40 {n})) (subst (λ z → z ≡ 0) (sym (m*n%n≡0 n 2)) refl)

helper-42 : (n : ℕ) → 2+ (n + 2+ (n + 0)) / 2 ≡ 2+ n
helper-42 n =
  begin
    2+ (n + 2+ (n + 0)) / 2
  ≡⟨⟩
    (2 * (2+ n)) / 2
  ≡⟨ subst (λ z → z / 2 ≡ ((2+ n) * 2) / 2) (sym (*-comm 2 (2+ n))) refl ⟩
    ((2+ n) * 2) / 2
  ≡⟨ m*n/n≡m (2+ n) 2 ⟩
    2+ n
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

toBin-*2' : {n m : ℕ} → m ≥ 2 * n → ⦃ _ : NonZero n ⦄ → toBin' (2 * n) m ≡ Zero (toBin' n m)
toBin-*2' {suc n} {zero} ()
toBin-*2' {suc zero} {suc zero} (s≤s ())
toBin-*2' {suc zero} {2+ m} (s≤s (s≤s H)) = refl
toBin-*2' {2+ n} {suc zero} (s≤s ())
toBin-*2' {2+ n} {2+ m} (s≤s (s≤s H)) rewrite (helper-41 n) = cong Zero (subst (λ z → toBin' z (suc m) ≡ (toBin' (2+ n) (2+ m))) (sym (helper-42 n)) (toBin≡toBin' {2+ n} {suc m} {2+ m} (P₁ {n} {m} H) (≤-trans (P₁ {n} {m} H) (s≤s (n≤1+n m)))))
  where
    P₁ : {n' m' : ℕ} → n' + 2+ (n' + 0) ≤ m' → suc m' ≥ 2+ n'
    P₁ {zero} {suc m'} P = s≤s (s≤s z≤n)
    P₁ {suc n'} {suc m'} (s≤s P) = s≤s (P₁ {n'} {m'} (≤-trans (subst (n' + 2+ (n' + 0) ≤_) (sym (+-suc n' (2+ (n' + 0)))) (n≤1+n (n' + 2+ (n' + 0)))) P))


toBin-*2 : {n : ℕ} → ⦃ _ : NonZero n ⦄ → toBin (2 * n) ≡ Zero (toBin n)
toBin-*2 {suc zero} = refl
toBin-*2 {2+ n} with toBin-*2' {2+ n} {2+ (n + 2+ (n + 0))} (n≤n (2+ (n + 2+ (n + 0))))
... | P rewrite P = cong Zero (toBin≡toBin' {2+ n} {2+ (n + 2+ (n + 0))} {2+ n} (s≤s (s≤s (n≤n+m (2+ (n + 0)) n))) (n≤n (2+ n)))

instance
  nonZeroPow2 : {n : ℕ} → NonZero (2^ n)
  nonZeroPow2 {n} with 2^n≡suc-m {n}
  ... | n' , P = subst NonZero (sym P) (record { nonZero = Data.Unit.tt })

-- The binary representation of 2^n (for any n ∈ ℕ) is a string of n zero-bits,
-- followed by a single one-bit.
toBin-pow2≡zeros-one : (n : ℕ) → toBin (2^ n) ≡ zeros n ++ One End
toBin-pow2≡zeros-one zero = refl
toBin-pow2≡zeros-one (suc n) =
  begin
    toBin (2^ (suc n))
  ≡⟨⟩
    toBin (2 * 2^ n)
  ≡⟨ toBin-*2 {2^ n} ⦃ nonZeroPow2 {n} ⦄ ⟩
    Zero (toBin (2^ n))
  ≡⟨ cong Zero (toBin-pow2≡zeros-one n) ⟩
    zeros (suc n) ++ One End
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- The binary representations of 2^n - 1 is a string of n 1-bits.
-- This follows directly from toBin-pow2≡zeros-one.
toBin-pred-pow2≡ones : (n : ℕ) → toBin (pred (2^ n)) ≡ ones n
toBin-pred-pow2≡ones zero = refl
toBin-pred-pow2≡ones (suc n) with toBin-pow2≡zeros-one (suc n)
... | P =
  begin
    toBin (pred (2^ (suc n)))
  ≡⟨ toBin-pred₀ (2^ (suc n)) (zeros n ++ One End) ⦃ nonZeroPow2 {suc n} ⦄ P ⟩
    One (simpl (bdecr (zeros n ++ One End)))
  ≡⟨ cong One (toBin-pred-pow2≡ones-helper n) ⟩
    One (ones n)
  ∎
  where
    open Relation.Binary.PropositionalEquality.≡-Reasoning

    toBin-pred-pow2≡ones-helper : (m : ℕ) → simpl (bdecr (zeros m ++ One End)) ≡ ones m
    toBin-pred-pow2≡ones-helper zero = refl
    toBin-pred-pow2≡ones-helper (suc m) = cong One (toBin-pred-pow2≡ones-helper m)


tailT : {n : ℕ} {A : Set} → Tree A n → RAL A 0 (toBin (pred (2^ n)))
tailT {zero} {A} _ = Nil
tailT {suc n} {A} (Node l r) rewrite toBin-pred-pow2≡ones (suc n) = subst (RAL A 0) tailT-helper (joinT (tailT l) (Cons₁ (subst (Tree A) (sym (length-toBin-2^ n)) r) Nil))
  where
    join-ones : (m : ℕ) → One (ones m) ≡ ones m ++ One End
    join-ones zero = refl
    join-ones (suc m) = cong One (join-ones m)

    tailT-helper : toBin (pred (2^ n)) ++ One End ≡ One (ones n)
    tailT-helper rewrite toBin-pred-pow2≡ones n = sym (join-ones n)

    length-toBin-2^ : (m : ℕ) → blength (toBin (pred (2^ m))) ≡ m
    length-toBin-2^ m with 2^n≡suc-m {m}
    ... | m' , P = subst (λ z → blength z ≡ m) (sym (toBin-pred-pow2≡ones m)) (len-ones {m})

++-congr : (n : ℕ) → (b : Bin) → One (ones n ++ b) ≡ ones n ++ One b
++-congr zero b = refl
++-congr (suc n) b = cong One (++-congr n b)

rtailT' : {n : ℕ} {A : Set} {b : Bin} ⦃ nz : NonZeroB b ⦄ → RAL A n b → RAL A 0 (ones n ++ bdecr b)
rtailT' {n} {A} {End} ⦃ () ⦄ ral
rtailT' {n} {A} {One b} ⦃ here ⦄ (Cons₁ t ral) = joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym (len-ones {n})) (Cons₀ ral))
rtailT' {n} {A} {Zero b} ⦃ there nz ⦄ (Cons₀ ral) = subst (RAL A 0) (++-congr n (bdecr b)) (rtailT' {suc n} {A} {b} ⦃ nz ⦄ ral)

rtailT : {A : Set} {b : Bin} ⦃ _ : NonZeroB b ⦄ → RAL A 0 b → RAL A 0 (bdecr b)
rtailT {A} {b} ⦃ nz ⦄ ral = rtailT' {zero} {A} {b} ⦃ nz ⦄ ral

-- Function graph for tail.
data RTail {n : ℕ} {A : Set} : {b b' : Bin} → RAL A n b → RAL A 0 b' → Set where
  rtail-zero : {b : Bin} {ral : RAL A (suc n) b} ⦃ nz : NonZeroB b ⦄ → RTail (Cons₀ ral) (rtailT' ⦃ nz ⦄ ral)
  rtail-one : {b : Bin} {t : Tree A n} {ral : RAL A (suc n) b} → RTail (Cons₁ t ral) (rtailT' ⦃ here ⦄ (Cons₁ t ral))

rtail-correct : {A : Set} {b : Bin} {ral : RAL A 0 b} {ral' : RAL A 0 (bdecr b)} {nz : NonZeroB b} → RTail ral ral' → rtailT {A} {b} ⦃ nz ⦄ ral ≡ ral'
rtail-correct {A} {One b} {Cons₁ t ral} {Cons₀ ral} {here} rtail-one = refl
rtail-correct {A} {Zero b} {Cons₀ ral} {ral'} {there nz} (rtail-zero {b} {ral} ⦃ nz' ⦄) = subst (λ z → rtailT' {0} {A} {Zero b} ⦃ there z ⦄ (Cons₀ ral) ≡ rtailT' {1} {A} {b} ⦃ nz' ⦄ ral) (sym (uniqueNonZeroB nz nz')) refl
  where
    uniqueNonZeroB : {b : Bin} → (nz : NonZeroB b) → (nz' : NonZeroB b) → nz ≡ nz'
    uniqueNonZeroB {End} () nz'
    uniqueNonZeroB {One b} here here = refl
    uniqueNonZeroB {Zero b} (there nz) (there nz') = cong there (uniqueNonZeroB {b} nz nz')


cost-tail : {A : Set} {n : ℕ} → Tree A n → ℕ
cost-tail (Leaf x) = 1
cost-tail (Node t₁ t₂) = suc (cost-tail t₁)

count-leading-zeros : (b : Bin) → ℕ
count-leading-zeros End = 0
count-leading-zeros (One b) = 0
count-leading-zeros (Zero b) = suc (count-leading-zeros b)

count-leading-ones : (b : Bin) → ℕ
count-leading-ones End = 0
count-leading-ones (One b) = suc (count-leading-ones b)
count-leading-ones (Zero b) = 0

cost-rtail : {n : ℕ} {A : Set} {b b' : Bin} {ral : RAL A n b} {ral' : RAL A 0 b'} → RTail ral ral' → ℕ
cost-rtail {_} {_} {b} g = suc (count-leading-zeros (simpl b))


-- credit-rtail : {n : ℕ} {A : Set} {b : Bin} {_ : NonZeroB b} → RAL A n b → ℕ
-- credit-rtail (Cons₁ t ral) = 0
-- credit-rtail {_} {_} {_} {there nz} (Cons₀ ral) = suc (credit-rtail {_} {_} {_} {nz} ral)

simpl-ral : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → RAL A n (simpl b)
simpl-ral {n} {A} {End} Nil = Nil
simpl-ral {n} {A} {One b} (Cons₁ x ral) = Cons₁ x (simpl-ral ral)
simpl-ral {n} {A} {Zero b} (Cons₀ ral) with simpl b | simpl-ral {suc n} {A} {b} ral
... | End | Nil = Nil
... | Zero b' | Cons₀ ral' = Cons₀ (Cons₀ ral')
... | One b' | Cons₁ x ral' = Cons₀ (Cons₁ x ral')

credit-rtail : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
credit-rtail Nil = 0
credit-rtail (Cons₁ x ral) = credit-rtail ral
credit-rtail {n} {A} {Zero b} (Cons₀ ral) with simpl b | simpl-ral ral
... | End | Nil = zero
... | _ | _ = suc (credit-rtail {suc n} {A} {b} ral)

credit-rtail-nonzero : {n : ℕ} {A : Set} {b : Bin} → ⦃ nz : NonZeroB (Zero b) ⦄ → (ral : RAL A (suc n) b) → credit-rtail (Cons₀ ral) ≡ suc (credit-rtail ral)
credit-rtail-nonzero {n} {A} {End} ⦃ there () ⦄ Nil
credit-rtail-nonzero {n} {A} {One b} (Cons₁ x ral) = refl
credit-rtail-nonzero {n} {A} {Zero b} ⦃ there nz ⦄ (Cons₀ ral) with simpl b in eq | simpl-ral ral
credit-rtail-nonzero {n} {A} {Zero b} ⦃ there nz ⦄ (Cons₀ ral) | End | Nil with nz | NonZeroB⇒simpl-Zero-comm b nz
credit-rtail-nonzero {n} {A} {Zero b} ⦃ there nz ⦄ (Cons₀ ral) | End | Nil | there nz' | q rewrite eq = ⊥-elim (absurd q)
  where
    absurd : End ≡ Zero End → ⊥
    absurd ()
credit-rtail-nonzero {n} {A} {Zero b} ⦃ there nz ⦄ (Cons₀ ral) | Zero b' | Cons₀ ral' = cong suc (credit-rtail-nonzero {suc n} {A} {b} ⦃ nz ⦄ ral)
credit-rtail-nonzero {n} {A} {Zero b} ⦃ there nz ⦄ (Cons₀ ral) | One b' | Cons₁ t ral' = cong suc (credit-rtail-nonzero {suc n} {A} {b} ⦃ nz ⦄ ral)

count-zeros : (b : Bin) → ℕ
count-zeros End = 0
count-zeros (One b) = count-zeros b
count-zeros (Zero b) = suc (count-zeros b)

lemma-1 : {n : ℕ} {A : Set} {b : Bin} → (ral : RAL A n b) → credit-rtail ral ≡ count-zeros (simpl b)
lemma-1 Nil = refl
lemma-1 (Cons₁ x ral) = lemma-1 ral
lemma-1 {n} {A} {Zero b} (Cons₀ ral) with simpl b in eq | simpl-ral ral
... | End | Nil = refl
... | Zero b' | Cons₀ ral' = cong suc (credit-rtail ral ≡⟨ lemma-1 ral ⟩ count-zeros (simpl b) ≡⟨ cong count-zeros eq ⟩ refl)
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
... | One b' | Cons₁ x ral' = cong suc (credit-rtail ral ≡⟨ lemma-1 ral ⟩ count-zeros (simpl b) ≡⟨ cong count-zeros eq ⟩ refl)
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

+-pred : (m n : ℕ) → ⦃ _ : NonZero n ⦄ → m + pred n ≡ pred (m + n)
+-pred zero (suc n) = refl
+-pred (suc m) (suc n) =
  begin
    suc m + pred (suc n)
  ≡⟨⟩
    suc m + n
  ≡⟨ sym (+-suc m n) ⟩
    m + suc n
  ≡⟨⟩
    pred (suc m + suc n)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

toBin-pred-pow2≡ones' : {m : ℕ} → (n : ℕ) → pred (2^ n) ≤ m → toBin' (pred (2^ n)) m ≡ ones n
toBin-pred-pow2≡ones' {m} zero H = refl
toBin-pred-pow2≡ones' {m} (suc n) H =
  begin
    toBin' (pred (2^ suc n)) m
  ≡⟨ toBin≡toBin' {pred (2^ suc n)} {m} {pred (2^ suc n)} H (n≤n (pred (2^ suc n))) ⟩
    toBin' (pred (2^ suc n)) (pred (2^ suc n))
  ≡⟨⟩
    toBin (pred (2^ suc n))
  ≡⟨ toBin-pred-pow2≡ones (suc n) ⟩
    ones (suc n)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- lemma-3 : {n : ℕ} {A : Set} {b : Bin} → ⦃ nz : NonZeroB b ⦄ → ⦃ nz' : NonZeroB (Zero b) ⦄ → (ral : RAL A (suc n) b) → rtailT' (Cons₀ ral) ≡ subst (RAL A 0) (++-congr n (bdecr b)) (rtailT' {suc n} {A} {b} ⦃ nz ⦄ ral)
-- lemma-3 {n} {A} {End} ⦃ () ⦄ ⦃ nz' ⦄ ral
-- lemma-3 {n} {A} {One b} ⦃ here ⦄ ⦃ there nz' ⦄ (Cons₁ x ral) = cong (subst (RAL A 0) (++-congr n (Zero b))) {!   !}
-- lemma-3 {n} {A} {Zero b} ⦃ there nz ⦄ ⦃ there nz' ⦄ (Cons₀ ral) = cong (subst (RAL A 0) (++-congr n (One (bdecr b)))) (lemma-3 {suc n} {A} {b} ⦃ nz ⦄ ⦃ nz' ⦄ ral)

-- rtailT' : {n : ℕ} {A : Set} {b : Bin} ⦃ nz : NonZeroB b ⦄ → RAL A n b → RAL A 0 (ones n ++ bdecr b)
-- rtailT' {n} {A} {End} ⦃ () ⦄ ral
-- rtailT' {n} {A} {One b} ⦃ here ⦄ (Cons₁ t ral) = joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym (len-ones {n})) (Cons₀ ral))
-- rtailT' {n} {A} {Zero b} ⦃ there nz ⦄ (Cons₀ ral) = subst (RAL A 0) (++-congr n (bdecr b)) (rtailT' {suc n} {A} {b} ⦃ nz ⦄ ral)


-- lemma-7 : {n : ℕ} {A : Set} {b : Bin} → ⦃ nz : NonZeroB (One b) ⦄ → (t : Tree A n) → (ral : RAL A (suc n) b) → rtailT' (Cons₁ t ral) ≡ 

lemma-6 : {n : ℕ} {A : Set} {b : Bin} → ⦃ nz : NonZeroB (One b) ⦄ → (t : Tree A n) → (ral : RAL A (suc n) b) → credit-rtail (rtailT' (Cons₁ t ral)) ≡ count-zeros (simpl (ones n ++ bdecr (One b)))
lemma-6 {n} {A} {b} t ral =
  begin
    credit-rtail (rtailT' {n} {A} {One b} (Cons₁ t ral))
  -- ≡⟨⟩
    -- credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym (len-ones {n})) (Cons₀ ral)))
  ≡⟨ lemma-1 (rtailT' {n} {A} {One b} (Cons₁ t ral)) ⟩
    count-zeros (simpl (ones n ++ bdecr (One b)))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

lemma-9 : (n : ℕ) → (b : Bin) → count-zeros (ones n ++ b) ≡ count-zeros b
lemma-9 zero End = refl
lemma-9 zero (One b) = refl
lemma-9 zero (Zero b) = refl
lemma-9 (suc n) End = lemma-9 n End
lemma-9 (suc n) (One b) =
  begin
    count-zeros (ones (suc n) ++ One b)
  ≡⟨⟩
    count-zeros (ones n ++ One b)
  ≡⟨ cong count-zeros (sym (++-congr n b)) ⟩
    count-zeros (One (ones n ++ b))
  ≡⟨ lemma-9 n b ⟩
    count-zeros (One b)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lemma-9 (suc n) (Zero b) = lemma-9 n (Zero b)

lemma-simpl-ones : (n : ℕ) → (b : Bin) → simpl (ones n ++ b) ≡ ones n ++ simpl b
lemma-simpl-ones zero b = refl
lemma-simpl-ones (suc n) b = cong One (lemma-simpl-ones n b)


lemma-8 : (n : ℕ) (b : Bin) → ⦃ nz : NonZeroB b ⦄ → suc (count-zeros (simpl b)) ≡ count-zeros (simpl (ones n ++ Zero b))
lemma-8 n End ⦃ () ⦄
lemma-8 zero (One b) ⦃ here ⦄ = refl
lemma-8 (suc n) (One b) ⦃ here ⦄ =
  begin
    suc (count-zeros (simpl (One b)))
  ≡⟨ sym (lemma-9 (suc n) (simpl (Zero (One b)))) ⟩
    count-zeros ((ones (suc n) ++ simpl (Zero (One b))))
  ≡⟨ cong count-zeros (sym (lemma-simpl-ones (suc n) (Zero (One b)))) ⟩
    count-zeros (simpl (ones (suc n) ++ Zero (One b)))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lemma-8 n (Zero b) ⦃ there nz ⦄ rewrite NonZeroB⇒simpl-Zero-comm b (there nz) =
  begin
    suc (count-zeros (Zero (simpl b)))
  ≡⟨ cong suc (lemma-8 0 b ⦃ nz ⦄) ⟩
    count-zeros (Zero (simpl (Zero b)))
  ≡⟨ cong count-zeros (sym (NonZeroB⇒simpl-Zero-comm (Zero b) (there (there nz)))) ⟩
    count-zeros (simpl (Zero (Zero b)))
  ≡⟨ sym (lemma-9 n (simpl (Zero (Zero b)))) ⟩
    count-zeros (ones n ++ simpl (Zero (Zero b)))
  ≡⟨ cong count-zeros (sym (lemma-simpl-ones n (Zero (Zero b)))) ⟩
    count-zeros (simpl (ones n ++ Zero (Zero b)))
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

-- NonZeroB⇒simpl-Zero-comm : (b : Bin) → NonZeroB (Zero b) -> simpl (Zero b) ≡ Zero (simpl b)
-- lemma-1 : {n : ℕ} {A : Set} {b : Bin} → (ral : RAL A n b) → credit-rtail ral ≡ count-zeros (simpl b)


-- lemma-2 : {n : ℕ} {A : Set} {b : Bin} → ⦃ nz : NonZeroB b ⦄ → (ral : RAL A n b) → credit-rtail (rtailT' ral) ≡ suc (credit-rtail ral) ∸ count-leading-zeros b
-- lemma-2 {n} {A} {One b} ⦃ nz ⦄ (Cons₁ t ral) =
--   begin
--     credit-rtail (rtailT' (Cons₁ t ral))
--   ≡⟨ lemma-1 {0} {A} {ones n ++ bdecr (One b)} (rtailT' (Cons₁ t ral)) ⟩
--     count-zeros (simpl (ones n ++ bdecr (One b)))
--   ≡⟨ cong count-zeros (lemma-simpl-ones n (bdecr (One b))) ⟩
--     count-zeros (ones n ++ simpl (bdecr (One b)))
--   ≡⟨ lemma-9 n (simpl (bdecr (One b))) ⟩
--     count-zeros (simpl (bdecr (One b)))
--   ≡⟨⟩
--     count-zeros (simpl (Zero b))
--   ≡⟨ {!   !} ⟩
--     suc (count-zeros (simpl b))
--   ≡⟨ cong suc (sym (lemma-1 {suc n} {A} {b} ral)) ⟩
--     suc (credit-rtail ral)
--   ≡⟨⟩
--     suc (credit-rtail (Cons₁ t ral)) ∸ count-leading-zeros (One b)
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- lemma-2 {n} {A} {Zero b} ⦃ nz ⦄ (Cons₀ ral) =
--   begin
--     credit-rtail (rtailT' (Cons₀ ral))
--   ≡⟨ {!   !} ⟩
--     suc (credit-rtail ral) ∸ count-leading-zeros b
--   ≡⟨⟩
--     suc (suc (credit-rtail ral)) ∸ suc (count-leading-zeros b)
--   ≡⟨ cong (_∸ suc (count-leading-zeros b)) (cong suc (sym (credit-rtail-nonzero {n} {A} {b} ⦃ nz ⦄ ral))) ⟩
--     suc (credit-rtail (Cons₀ ral)) ∸ suc (count-leading-zeros b)
--   ≡⟨⟩
--     suc (credit-rtail (Cons₀ ral)) ∸ count-leading-zeros (Zero b)
--   ∎
--   where open Relation.Binary.PropositionalEquality.≡-Reasoning
-- credit-rtail-nonzero : {n : ℕ} {A : Set} {b : Bin} → ⦃ nz : NonZeroB (Zero b) ⦄ → (ral : RAL A (suc n) b) → credit-rtail (Cons₀ ral) ≡ suc (credit-rtail ral)
  
-- 1010   | 
-- 1011   | 0 | 2 | 1 = 2
-- 1100   | 2 | 1 | 2 = 2
-- 1101   | 0 | 2 | 1 = 2
-- 1110   | 1 | 1 | 1 = 2
-- 1111   | 0 | 1 | 0 = 2
-- 1 0000 | 4 | 0 | 4 = 1
-- 1 0001 | 0 | 4 | 3 = 2
-- 1 0002 | 0 | 4 | 3 = 2

lemma-11 : (b : Bin) → count-zeros (bdecr (One b)) ≡ suc (count-zeros b)
lemma-11 End = refl
lemma-11 (Zero b) = refl
lemma-11 (One b) = lemma-11 b

simpl-Zero : (b : Bin) → simpl (Zero b) ≡ Zero (simpl b) ⊎ simpl (Zero b) ≡ End
simpl-Zero End = inj₂ refl
simpl-Zero (One b) = inj₁ refl
simpl-Zero (Zero b) with simpl b
... | End = inj₂ refl
... | Zero b' = inj₁ refl
... | One b' = inj₁ refl

lemma-12 : (b b' : Bin) → simpl (Zero b) ≡ Zero b' → simpl b ≡ b'
lemma-12 (One b) (One b') refl = refl
lemma-12 (Zero b) End H with simpl b in eq
... | End = refl
... | Zero b' = ⊥-elim (absurd H)
  where
    absurd : Zero (Zero (Zero b')) ≡ Zero End → ⊥
    absurd ()
... | One b' = ⊥-elim (absurd H)
  where
    absurd : Zero (Zero (One b')) ≡ Zero End → ⊥
    absurd ()
-- lemma-12 (Zero b) End H with simpl-Zero b
-- ... | inj₁ x = {!   !}
-- ... | inj₂ y = y
lemma-12 (Zero b) (One b') H with simpl (Zero b)
lemma-12 (Zero b) (One b') H | End = ⊥-elim (absurd H)
  where
    absurd : End ≡ Zero (One b') → ⊥
    absurd ()
lemma-12 (Zero b) (One b') H | Zero b'' = ⊥-elim (absurd H)
  where
    absurd : Zero (Zero b'') ≡ Zero (One b') → ⊥
    absurd ()
lemma-12 (Zero b) (One b') H | One b'' with H
lemma-12 (Zero b) (One b') H | One b'' | refl = refl
lemma-12 (Zero b) (Zero b') H with simpl (Zero b)
lemma-12 (Zero b) (Zero b') H | End = ⊥-elim (absurd H)
  where
    absurd : End ≡ Zero (Zero b') → ⊥
    absurd ()
lemma-12 (Zero b) (Zero b') H | Zero b'' with H
lemma-12 (Zero b) (Zero b') H | Zero b'' | refl = refl
lemma-12 (Zero b) (Zero b') H | One b'' = ⊥-elim (absurd H)
  where
    absurd : Zero (One b'') ≡ Zero (Zero b') → ⊥
    absurd ()

-- simpl-helper-2 : (b b' : Bin) → simpl b ≡ One b' → ∃ λ b'' → b ≡ One b''

-- lemma-10 : (b : Bin) → suc (count-leading-zeros b) + count-zeros (simpl (bdecr b)) ∸ count-zeros (simpl b) ≤ 2
-- lemma-10 End = s≤s z≤n
-- -- lemma-10 (One b) rewrite lemma-11 b = {!   !}
-- lemma-10 (One b) with simpl (Zero b) in eq
-- lemma-10 (One b) | End = ≤-trans (m∸n≤m 1 (count-zeros (simpl b))) (s≤s z≤n)
-- lemma-10 (One b) | One b' with simpl-helper-2 (Zero b) b' eq
-- lemma-10 (One b) | One b' | ()
-- lemma-10 (One b) | Zero b' =
--   begin
--     suc (count-zeros (Zero b')) ∸ count-zeros (simpl b)
--   ≡⟨ cong (suc (count-zeros (Zero b')) ∸_) (cong count-zeros (lemma-12 b b' eq)) ⟩
--     suc (count-zeros (Zero b')) ∸ count-zeros b'
--   ≡⟨ +-∸-assoc 2 {count-zeros b'} {count-zeros b'} (n≤n (count-zeros b')) ⟩
--     2+ ((count-zeros b') ∸ count-zeros b')
--   ≡⟨ cong 2+ (n∸n≡0 (count-zeros b')) ⟩
--     2
--   ∎
--   where open Data.Nat.Properties.≤-Reasoning
-- lemma-10 (Zero b) with simpl (Zero b) in eq
-- lemma-10 (Zero b) | End = {!   !}
-- lemma-10 (Zero b) | Zero b' = {!   !}
-- lemma-10 (Zero b) | One b' = {!   !}

--
--
--
--
--
--



-- cost-rtail : {n : ℕ} {A : Set} {b b' : Bin} {ral : RAL A n b} {ral' : RAL A 0 b'} → RTail ral ral' → ℕ
-- cost-rtail {_} {_} {b} g = suc (count-leading-zeros (simpl b))

-- count-leading-zeros : (b : Bin) → ℕ
-- count-leading-zeros End = 0
-- count-leading-zeros (One b) = 0
-- count-leading-zeros (Zero b) = suc (count-leading-zeros b)

-- credit-rtail : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
-- credit-rtail Nil = 0
-- credit-rtail (Cons₁ x ral) = credit-rtail ral
-- credit-rtail {n} {A} {Zero b} (Cons₀ ral) with simpl b | simpl-ral ral
-- ... | End | Nil = zero
-- ... | _ | _ = suc (credit-rtail {suc n} {A} {b} ral)

-- simpl-Zero=NonZeroB-or-End : (b : Bin) → (simpl (Zero b) ≡ Zero (simpl b) × NonZeroB b) ⊎ simpl (Zero b) ≡ End

lemma-4 : (b : Bin) → ⦃ nz : NonZeroB b ⦄ → suc (count-leading-zeros (simpl (Zero b))) + count-zeros (simpl (bdecr b)) ∸ count-zeros (simpl (Zero b)) ≤ 2
lemma-4 End = s≤s z≤n
lemma-4 (One b) with simpl-Zero=NonZeroB-or-End b
... | inj₁ (eq , nz) rewrite eq =
  begin
    2+ (count-zeros (simpl b)) ∸ count-zeros (simpl b)
  ≡⟨ +-∸-assoc 2 {count-zeros (simpl b)} {count-zeros (simpl b)} (n≤n (count-zeros (simpl b))) ⟩
    2+ ((count-zeros (simpl b)) ∸ count-zeros (simpl b))
  ≡⟨ cong 2+ (n∸n≡0 (count-zeros (simpl b))) ⟩
    2
  ∎
  where open Data.Nat.Properties.≤-Reasoning
... | inj₂ eq rewrite eq = ≤-trans (m∸n≤m 1 (count-zeros (simpl b))) (s≤s z≤n)
lemma-4 (Zero b) ⦃ there nz ⦄ rewrite NonZeroB⇒simpl-Zero-comm (Zero b) (there (there nz)) = lemma-4 b ⦃ nz ⦄
-- lemma-4 (Zero b) ⦃ nz ⦄ with simpl-Zero=NonZeroB-or-End (Zero b)
-- -- ... | inj₁ (eq , nz) rewrite eq = lemma-4 b
-- ... | inj₁ (eq , there nz') rewrite eq = lemma-4 b ⦃ nz' ⦄
-- ... | inj₂ eq rewrite eq = {!   !}

-- joinT : {n : ℕ} {b b' : Bin} {A : Set} →
--   RAL A n b →
--   RAL A (n + blength b) b' →
--   RAL A n (b ++ b')
-- joinT {n} {b} {b'} {A} Nil ral' = subst (λ z → RAL A z b') (n+0≡n n) ral'
-- joinT {n} {One b} {b'} {A} (Cons₁ t ral) ral' =
--   Cons₁ t (joinT {suc n} {b} {b'} {A} ral (subst (λ z → RAL A z b') (+-suc n (blength b)) ral'))
-- joinT {n} {Zero b} {b'} {A} (Cons₀ ral) ral' = Cons₀ (joinT ral (subst (λ z → RAL A z b') (+-suc n (blength b)) ral'))

-- credit-rtail : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
-- credit-rtail Nil = 0
-- credit-rtail (Cons₁ x ral) = credit-rtail ral
-- credit-rtail {n} {A} {Zero b} (Cons₀ ral) with simpl b | simpl-ral ral
-- ... | End | Nil = zero
-- ... | _ | _ = suc (credit-rtail {suc n} {A} {b} ral)

-- lemma-14 : {n : ℕ} {A : Set} {b : Bin} → (ral : RAL A n b) → joinT Nil ral ≡ ral
-- lemma-14 {n} {A} {b} ral = ?

subst-app : ∀ {ℓ ℓ'} {A : Set ℓ} {B : A → Set ℓ'} {C : Set}
            (f : ∀ {x} → B x → C) {x y : A} (eq : x ≡ y) (v : B x) →
            f (subst B eq v) ≡ f v
subst-app f refl v = refl

credit-rtail-subst : ∀ {A : Set} {b' : Bin} (n : ℕ) (ral' : RAL A (n + 0) b') →
  credit-rtail (subst (λ z → RAL A z b') (n+0≡n n) ral') ≡ credit-rtail ral'
credit-rtail-subst n ral' = subst-app credit-rtail (n+0≡n n) ral'

simpl-maybe : (b b' : Bin) → Bin
simpl-maybe b b' with simpl b'
... | End = simpl b
... | _ = b

simpl-maybe-End : (b : Bin) → simpl-maybe End b ≡ End
simpl-maybe-End End = refl
simpl-maybe-End (Zero b) with simpl (Zero b)
... | End = refl
... | Zero _ = refl
... | One _ = refl
simpl-maybe-End (One b) with simpl (One b)
... | End = refl
... | Zero _ = refl
... | One _ = refl

simpl-maybe-One : (b b' : Bin) → simpl-maybe b (One b') ≡ b
simpl-maybe-One b b' with simpl (One b')
... | w = refl

lemma-15 : (b b' : Bin) → count-zeros (simpl-maybe b b') ≡ count-zeros (simpl-maybe (One b) b')
lemma-15 b End = refl
lemma-15 b (One b') = refl
lemma-15 b (Zero b') with simpl b'
... | End = refl
... | Zero b'' = refl
... | One b'' = refl

++-End : (b : Bin) → b ++ End ≡ b
++-End End = refl
++-End (Zero b) = cong Zero (++-End b)
++-End (One b) = cong One (++-End b)



-- simpl-++ : (b b' : Bin) → simpl b' ≡ End → simpl (b ++ b') ≡ simpl b
-- simpl-++ End End H = H
-- simpl-++ End (Zero b') H = H
-- simpl-++ (One b) End H = cong One (simpl-++ b End H)
-- simpl-++ (One b) (Zero b') H = cong One (simpl-++ b (Zero b') H)
-- simpl-++ (Zero b) End H rewrite ++-End b = refl
-- simpl-++ (Zero b) (Zero b') H with simpl-Zero=NonZeroB-or-End b | simpl-Zero=NonZeroB-or-End (b ++ Zero b')
-- ... | inj₁ (eq , nz) | inj₁ (eq' , nz') rewrite eq rewrite eq' = cong Zero (simpl-++ b (Zero b') H)
-- ... | inj₁ (eq , nz) | inj₂ eq' rewrite eq rewrite eq' = {!   !}
-- ... | inj₂ eq | inj₁ (eq' , nz') rewrite eq rewrite eq' = {!   !}
-- ... | inj₂ eq | inj₂ eq' rewrite eq rewrite eq' = refl
-- simpl-Zero=NonZeroB-or-End

lemma-17 : (b b' : Bin) → simpl (b ++ One b') ≡ b ++ One (simpl b')
lemma-17 End b' = refl
lemma-17 (One b) b' = cong One (lemma-17 b b')
lemma-17 (Zero b) b' with simpl-Zero=NonZeroB-or-End (b ++ One b')
... | inj₁ (eq , nz) rewrite eq = cong Zero (lemma-17 b b')
... | inj₂ eq = ⊥-elim (absurd (Zero b) b' eq)
  where
    absurd : (g g' : Bin) → simpl (g ++ One g') ≡ End → ⊥
    absurd (Zero g) g' H = absurd g g' (simpl-zero=End (g ++ One g') H)

lemma-17' : (b b' : Bin) → ⦃ nz : NonZeroB b' ⦄ → simpl (b ++ b') ≡ b ++ simpl b'
lemma-17' End b' ⦃ nz ⦄ = refl
lemma-17' (One b) b' ⦃ nz ⦄ = cong One (lemma-17' b b')
lemma-17' (Zero b) b' ⦃ nz ⦄ with simpl-Zero=NonZeroB-or-End (b ++ b')
... | inj₁ (eq , nz) rewrite eq = cong Zero (lemma-17' b b')
... | inj₂ eq = ⊥-elim (absurd (Zero b) b' eq)
  where
    absurd : (g g' : Bin) → ⦃ nz' : NonZeroB g' ⦄ → simpl (g ++ g') ≡ End → ⊥
    absurd End (Zero g') ⦃ there nz' ⦄ H = absurd End g' ⦃ nz' ⦄ (simpl-zero=End g' H)
    absurd (Zero g) End ⦃ () ⦄ H
    absurd (Zero g) g' ⦃ nz' ⦄ H = absurd g g' ⦃ nz' ⦄ (simpl-zero=End (g ++ g') H)

-- simpl-zero=End : (b : Bin) → simpl (Zero b) ≡ End → simpl b ≡ End

count-zeros-++ : (b b' : Bin) → count-zeros (b ++ b') ≡ count-zeros b + count-zeros b'
count-zeros-++ End b' = refl
count-zeros-++ (One b) b' = count-zeros-++ b b'
count-zeros-++ (Zero b) b' = cong suc (count-zeros-++ b b')

simpl-++ : (g g' : Bin) → simpl g' ≡ End → simpl (g ++ g') ≡ simpl g
simpl-++ End g' H = H
simpl-++ (One g) g' H = cong One (simpl-++ g g' H)
simpl-++ (Zero g) g' H rewrite simpl-++ g g' H = refl

lemma-16 : (b b' : Bin) → count-zeros (simpl (b ++ b')) ≡ count-zeros (simpl-maybe b b') + count-zeros (simpl b')
lemma-16 b End rewrite ++-End b = +-comm 0 (count-zeros (simpl b))
lemma-16 b (One b') rewrite simpl-maybe-One b b' rewrite lemma-17 b b' = count-zeros-++ b (One (simpl b'))
lemma-16 b (Zero b') with simpl-Zero=NonZeroB-or-End b'
... | inj₁ (eq , nz) rewrite eq rewrite lemma-17' b (Zero b') ⦃ there nz ⦄ rewrite NonZeroB⇒simpl-Zero-comm b' (there nz) = count-zeros-++ b (Zero (simpl b'))
... | inj₂ eq rewrite eq rewrite simpl-++ b (Zero b') eq = +-comm 0 (count-zeros (simpl b))


lemma-13 : {n : ℕ} {A : Set} {b b' : Bin} → (ral : RAL A n b) → (ral' : RAL A (n + blength b) b') → credit-rtail (joinT ral ral') ≡ count-zeros (simpl-maybe b b') + count-zeros (simpl b')
lemma-13 {n} {A} {End} {b'} Nil ral' =
  begin
    credit-rtail (joinT Nil ral')
  ≡⟨ credit-rtail-subst {A} {b'} n ral' ⟩
    credit-rtail ral'
  ≡⟨⟩
    credit-rtail {n} {A} Nil + credit-rtail ral'
  ≡⟨ cong (credit-rtail {n} {A} Nil +_) (lemma-1 {n + blength End} {A} {b'} ral') ⟩
    credit-rtail {n} {A} Nil + count-zeros (simpl b')
  ≡⟨ cong (_+ count-zeros (simpl b')) refl ⟩
    count-zeros End + count-zeros (simpl b')
  ≡⟨ cong (_+ count-zeros (simpl b')) (cong count-zeros (sym (simpl-maybe-End b'))) ⟩
    count-zeros (simpl-maybe End b') + count-zeros (simpl b')
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lemma-13 {n} {A} {One b} {b'} (Cons₁ x ral) ral' =
  begin
    credit-rtail (joinT (Cons₁ x ral) ral')
  ≡⟨⟩
    credit-rtail (joinT ral (subst (λ z → RAL A z b') (+-suc n (blength b)) ral'))
  ≡⟨ lemma-13 {suc n} {A} {b} {b'} ral (subst (λ z → RAL A z b') (+-suc n (blength b)) ral') ⟩
  --   count-zeros b + count-zeros (simpl b')
    count-zeros (simpl-maybe b b') + count-zeros (simpl b')
  ≡⟨ cong (_+ count-zeros (simpl b')) (lemma-15 b b') ⟩
    count-zeros (simpl-maybe (One b) b') + count-zeros (simpl b')
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
lemma-13 {n} {A} {Zero b} {b'} (Cons₀ ral) ral' =
  begin
    credit-rtail (joinT (Cons₀ ral) ral')
  ≡⟨⟩
    credit-rtail (Cons₀ ((joinT ral (subst (λ z → RAL A z b') (+-suc n (blength b)) ral'))))
  ≡⟨ lemma-1 {n} {A} {Zero (b ++ b')} (Cons₀ ((joinT ral (subst (λ z → RAL A z b') (+-suc n (blength b)) ral')))) ⟩
    count-zeros (simpl (Zero (b ++ b')))
  ≡⟨ lemma-16 (Zero b) b' ⟩
    count-zeros (simpl-maybe (Zero b) b') + count-zeros (simpl b')
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

lemma-18 : (b : Bin) → suc (count-zeros (simpl (Zero b))) ∸ count-zeros (simpl b) ≤ 2
lemma-18 End = s≤s z≤n
lemma-18 (One b) =
  begin
    suc (count-zeros (simpl (Zero (One b)))) ∸ count-zeros (simpl b)
  ≡⟨⟩
    2+ (count-zeros (simpl b)) ∸ count-zeros (simpl b)
  ≡⟨ +-∸-assoc 2 (n≤n (count-zeros (simpl b))) ⟩
    2+ ((count-zeros (simpl b)) ∸ count-zeros (simpl b))
  ≡⟨ cong 2+ (n∸n≡0 (count-zeros (simpl b))) ⟩
    2
  ∎
  where open Data.Nat.Properties.≤-Reasoning
lemma-18 (Zero b) with simpl-Zero=NonZeroB-or-End b
... | inj₁ (eq , nz) rewrite eq = helper (count-zeros (simpl b))
  where
    helper : (n : ℕ) → 2+ n ∸ n ≤ 2
    helper n =
      begin
        2+ n ∸ n
      ≡⟨ +-∸-assoc 2 (n≤n n) ⟩
        2+ (n ∸ n)
      ≡⟨ cong 2+ (n∸n≡0 n) ⟩
        2
      ∎
      where open Data.Nat.Properties.≤-Reasoning
... | inj₂ eq rewrite eq = s≤s z≤n

amortized-cost-rtail : {n : ℕ} {A : Set} {b b' : Bin} {ral : RAL A n b} {ral' : RAL A 0 b'} → RTail ral ral' → ℕ
amortized-cost-rtail {_} {_} {b} {b'} {ral} {ral'} g = cost-rtail g + credit-rtail {_} {_} {_} ral' ∸ credit-rtail {_} {_} {_} ral

amortized-cost-rtail-bound : {n : ℕ} {A : Set} {b b' : Bin} {ral : RAL A n b} {ral' : RAL A 0 b'} → (g : RTail ral ral') → amortized-cost-rtail g ≤ 2
amortized-cost-rtail-bound {n} {A} {Zero b} {_} {Cons₀ ral} {_} rtail-zero =
  begin
    amortized-cost-rtail {n} {A} {Zero b} {One (ones n ++ bdecr b)} {Cons₀ ral} {rtailT' ral} rtail-zero
  ≡⟨⟩
    cost-rtail {n} {A} {Zero b} {One (ones n ++ bdecr b)} (rtail-zero {_} {_} {_} {ral}) + credit-rtail (rtailT' ral) ∸ credit-rtail (Cons₀ ral)
  ≡⟨⟩
    suc (count-leading-zeros (simpl (Zero b))) + credit-rtail (rtailT' ral) ∸ credit-rtail (Cons₀ ral)
  ≡⟨ cong (suc (count-leading-zeros (simpl (Zero b))) + credit-rtail (rtailT' ral) ∸_) (lemma-1 {n} {A} {Zero b} (Cons₀ ral)) ⟩
    suc (count-leading-zeros (simpl (Zero b))) + credit-rtail (rtailT' ral) ∸ count-zeros (simpl (Zero b))
  ≡⟨ cong (_∸ count-zeros (simpl (Zero b))) (cong (suc (count-leading-zeros (simpl (Zero b))) +_) (lemma-1 {0} {A} {ones (suc n) ++ bdecr b} (rtailT' ral))) ⟩
    suc (count-leading-zeros (simpl (Zero b))) + count-zeros (simpl (ones (suc n) ++ bdecr b)) ∸ count-zeros (simpl (Zero b))
  ≡⟨ cong (_∸ count-zeros (simpl (Zero b))) (cong (suc (count-leading-zeros (simpl (Zero b))) +_) (cong count-zeros (lemma-simpl-ones (suc n) (bdecr b)))) ⟩
    suc (count-leading-zeros (simpl (Zero b))) + count-zeros (ones (suc n) ++ simpl (bdecr b)) ∸ count-zeros (simpl (Zero b))
  ≡⟨ cong (_∸ count-zeros (simpl (Zero b))) (cong (suc (count-leading-zeros (simpl (Zero b))) +_) (lemma-9 (suc n) (simpl (bdecr b)))) ⟩
    suc (count-leading-zeros (simpl (Zero b))) + count-zeros (simpl (bdecr b)) ∸ count-zeros (simpl (Zero b))
  ≤⟨ lemma-4 b ⟩
    2
  ∎
  where open Data.Nat.Properties.≤-Reasoning
amortized-cost-rtail-bound {n} {A} {One b} {_} {Cons₁ t ral} {_} rtail-one =
  begin
    amortized-cost-rtail {n} {A} {One b} {ones n ++ Zero b} {Cons₁ t ral} {joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))} rtail-one
  ≡⟨⟩
    cost-rtail {n} {A} {One b} {ones n ++ Zero b} {Cons₁ t ral} {_} rtail-one + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸ credit-rtail (Cons₁ t ral)
  ≡⟨⟩
    1 + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸ credit-rtail (Cons₁ t ral)
  ≡⟨⟩
    1 + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸ credit-rtail ral
  ≡⟨ cong (1 + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸_) (lemma-1 ral) ⟩
    1 + credit-rtail (joinT (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral))) ∸ count-zeros (simpl b)
  ≡⟨ cong (_∸ count-zeros (simpl b)) (cong suc (lemma-13 {0} {A} {ones n} {Zero b} (subst (RAL A 0) (toBin-pred-pow2≡ones n) (tailT t)) (subst (λ z → RAL A z (Zero b)) (sym len-ones) (Cons₀ ral)))) ⟩
    -- suc (count-zeros (ones n) + count-zeros (simpl (Zero b))) ∸ count-zeros (simpl b)
    suc (count-zeros (simpl-maybe (ones n) (Zero b)) + count-zeros (simpl (Zero b))) ∸ count-zeros (simpl b)
  -- ≡⟨ {!  lemma-16 (ones n) (Zero b) !} ⟩
  ≡⟨ cong (_∸ count-zeros (simpl b)) (cong suc (sym (lemma-16 (ones n) (Zero b)))) ⟩
    suc (count-zeros (simpl (ones n ++ Zero b))) ∸ count-zeros (simpl b)
  ≡⟨ cong (_∸ count-zeros (simpl b)) (cong suc (cong count-zeros (lemma-simpl-ones n (Zero b)))) ⟩
    suc (count-zeros (ones n ++ simpl (Zero b))) ∸ count-zeros (simpl b)
  ≡⟨ cong (_∸ count-zeros (simpl b)) (cong suc (lemma-9 n (simpl (Zero b)))) ⟩
    suc (count-zeros (simpl (Zero b))) ∸ count-zeros (simpl b)
  ≤⟨ lemma-18 b ⟩
    2
  ∎
  where open Data.Nat.Properties.≤-Reasoning
















--
-- Lookup
--


-- Function graph for lookup in a tree.
data LookupT {A : Set} : (n : ℕ) → Path n → Tree A n → A → Set where
  lookup-leaf : {x : A} → LookupT 0 Here (Leaf x) x
  lookup-left : {n : ℕ} {p : Path n} {t₁ t₂ : Tree A n} → LookupT n p t₁ (T.lookup t₁ p) → LookupT (suc n) (Left p) (Node t₁ t₂) (T.lookup t₁ p)
  lookup-right : {n : ℕ} {p : Path n} {t₁ t₂ : Tree A n} → LookupT n p t₂ (T.lookup t₂ p) → LookupT (suc n) (Right p) (Node t₁ t₂) (T.lookup t₂ p)

-- Function graph for lookup in a RAL.
data Lookup {A : Set} : (n : ℕ) → (b : Bin) → Pos n b → RAL A n b → A → Set where
  lookup-here : {n : ℕ} {b : Bin} {t : Tree A n} {p : Path n} {ral : RAL A (suc n) b} →
    LookupT {A} n p t (T.lookup t p) → Lookup n (One b) (Here p) (Cons₁ t ral) (T.lookup t p)
  lookup-there₀ : {n : ℕ} {b : Bin} {ral : RAL A (suc n) b} {p : Path n} {t : Tree A n} {pos : Pos (suc n) b} →
    Lookup (suc n) b pos ral (lookup ral pos) → Lookup n (Zero b) (There₀ pos) (Cons₀ ral) (lookup ral pos)
  lookup-there₁ : {n : ℕ} {b : Bin} {ral : RAL A (suc n) b} {p : Path n} {t : Tree A n} {t' : Tree A n} {pos : Pos (suc n) b} →
    Lookup (suc n) b pos ral (lookup ral pos) → Lookup n (One b) (There₁ pos) (Cons₁ t' ral) (lookup ral pos)

-- Cost-function for finding an element in a tree. This is equivalent to the depth of the tree.
cost-find-tree : {A : Set} {x : A} {n : ℕ} {p : Path n} {t : Tree A n} → LookupT {A} n p t x → ℕ
cost-find-tree {A} {x} {n} {p} {t} lookup-leaf = 0
cost-find-tree {A} {x} {suc n} {Left p} {Node t _} (lookup-left l) = suc (cost-find-tree {A} {x} {n} {p} {t} l)
cost-find-tree {A} {x} {suc n} {Right p} {Node _ t} (lookup-right l) = suc (cost-find-tree {A} {x} {n} {p} {t} l)

-- Cost-function for finding the correct tree, this is equivalent to the index of that tree.
cost-lookup : {A : Set} {x : A} {n : ℕ} {b : Bin} {pos : Pos n b} {ral : RAL A n b} → Lookup {A} n b pos ral x → ℕ
cost-lookup {A} {x} {n} {One b} {Here p} (lookup-here l) = cost-find-tree l
cost-lookup {A} {x} {n} {Zero b} {There₀ pos} (lookup-there₀ l) = suc (cost-lookup l)
cost-lookup {A} {x} {n} {b} {pos} (lookup-there₁ l) = suc (cost-lookup l)


len-tree≡2^depth : {A : Set} {n : ℕ} → (t : Tree A n) → T.len t ≡ 2^ n
len-tree≡2^depth {A} {zero} (Leaf x) = refl
len-tree≡2^depth {A} {suc n} (Node t₁ t₂) with len-tree≡2^depth t₁ | len-tree≡2^depth t₂
... | P₁ | P₂ rewrite P₁ rewrite P₂ = subst (λ z → 2^ n + 2^ n ≡ 2^ n + z) (sym (n+0≡n (2^ n))) refl


search-tree-cost' : {n : ℕ} → Path n → ℕ
search-tree-cost' Here = 0
search-tree-cost' (Left p) = suc (search-tree-cost' p)
search-tree-cost' (Right p) = suc (search-tree-cost' p)

search-tree-cost : {n : ℕ} {b : Bin} → Pos n b → ℕ
search-tree-cost (Here p) = search-tree-cost' p
search-tree-cost (There₀ pos) = search-tree-cost pos
search-tree-cost (There₁ pos) = search-tree-cost pos

find-tree-cost : {n : ℕ} {b : Bin} → Pos n b → ℕ
find-tree-cost {n} {b} (Here x) = 0
find-tree-cost {n} {b} (There₀ pos) = suc (find-tree-cost pos)
find-tree-cost {n} {b} (There₁ pos) = suc (find-tree-cost pos)

fromBin-zeros-one' : {m n : ℕ} → fromBin' m (zeros n ++ One End) ≡ 2^ (m + n)
fromBin-zeros-one' {zero} {zero} = refl
fromBin-zeros-one' {zero} {suc n} = fromBin-zeros-one' {1} {n}
fromBin-zeros-one' {suc m} {zero} rewrite n+0≡n m rewrite n+0≡n (2^ m + (2^ m + 0)) = refl
fromBin-zeros-one' {suc m} {suc n} =
  begin
    fromBin' (suc m) (zeros (suc n) ++ One End)
  ≡⟨⟩
    fromBin' (suc m) (Zero (zeros n ++ One End))
  ≡⟨⟩
    fromBin' (2+ m) (zeros n ++ One End)
  ≡⟨ fromBin-zeros-one' {2+ m} {n} ⟩
    2^ (2+ m + n)
  ≡⟨ subst (λ z → 2^ z ≡ 2^ (suc m + suc n)) (+-suc (suc m) n) refl ⟩
    2^ (suc m + suc n)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning

fromBin-zeros-one : {n : ℕ} → fromBin (zeros n ++ One End) ≡ 2^ n
fromBin-zeros-one {n} = fromBin-zeros-one' {0} {n}


pos2bin : {n : ℕ} {b : Bin} → (pos : Pos n b) → Bin
pos2bin (Here x) = One End
pos2bin (There₀ pos) = Zero (pos2bin pos)
pos2bin (There₁ pos) = One (pos2bin pos)

find-tree-cost=length-pos2bin : {n : ℕ} {b : Bin} → (pos : Pos n b) → suc (find-tree-cost pos) ≡ blength (pos2bin pos)
find-tree-cost=length-pos2bin (Here _) = refl
find-tree-cost=length-pos2bin (There₀ pos) = cong suc (find-tree-cost=length-pos2bin pos)
find-tree-cost=length-pos2bin (There₁ pos) = cong suc (find-tree-cost=length-pos2bin pos)

2^-length=zeros-one : {b : Bin} → 2^ (blength b) ≡ fromBin (zeros (blength b) ++ One End)
2^-length=zeros-one {b} rewrite sym (fromBin-zeros-one {blength b}) = refl


pow2-find-tree-cost-helper-5 : {m n : ℕ} {b : Bin} → (H : suc m ≤ n) → (pos : Pos n b) → fromBin' m (zeros (blength (pos2bin pos)) ++ One End) ≤ fromBin' n (pos2bin pos)
pow2-find-tree-cost-helper-5 {m} {n} {End} H ()
pow2-find-tree-cost-helper-5 {m} {n} {One b} H (Here x) rewrite n+0≡n (2^ (suc m)) rewrite n+0≡n (2^ n) = pow2-≤ {suc m} {n} H
pow2-find-tree-cost-helper-5 {m} {n} {One b} H (There₁ pos) = ≤-trans (pow2-find-tree-cost-helper-5 {suc m} {suc n} {b} (s<s H) pos) (n≤m+n (2^ n) (fromBin' (suc n) (pos2bin pos)))
pow2-find-tree-cost-helper-5 {m} {n} {Zero b} H (There₀ pos) = pow2-find-tree-cost-helper-5 {suc m} {suc n} {b} (s<s H) pos

pow2-find-tree-cost-helper-4 : {n : ℕ} {b : Bin} → (pos : Pos 0 b) → 2^ (pred (blength (pos2bin pos))) ≤ fromBin' n (pos2bin pos)
pow2-find-tree-cost-helper-4 {n} {End} ()
pow2-find-tree-cost-helper-4 {n} {One b} (Here x) with 2^n≡suc-m {n}
... | _ , P rewrite P = s≤s z≤n
pow2-find-tree-cost-helper-4 {n} {One b} (There₁ pos) rewrite 2^-length=zeros-one {pos2bin pos} = ≤-trans (≤-trans (pow2-find-tree-cost-helper-5 {0} {1} {b} (s≤s z≤n) pos) (helper-101 {1} {suc n} {pos2bin pos} (s≤s z≤n))) (n≤m+n (2^ n) (fromBin' (suc n) (pos2bin pos)))
pow2-find-tree-cost-helper-4 {n} {Zero b} (There₀ pos) rewrite 2^-length=zeros-one {pos2bin pos} = ≤-trans (pow2-find-tree-cost-helper-5 {0} {1} {b} (s≤s z≤n) pos) (helper-101 {1} {suc n} {pos2bin pos} (s≤s z≤n))

pow2-find-tree-cost : {A : Set} {b : Bin} {pos : Pos 0 b} {ral : RAL A 0 b} → 2^ (find-tree-cost pos) ≤ length ral
pow2-find-tree-cost {A} {b} {pos} {ral} =
  subst (λ z → 2^ z ≤ length ral) (sym (suc-to-pred (find-tree-cost=length-pos2bin pos))) (subst (2^ (pred (blength (pos2bin pos))) ≤_) (sym (length=fromBin' ral)) (≤-trans (pow2-find-tree-cost-helper-4 pos) (pos2Bin≤ {0} {0} b pos)))
  where
    length=fromBin' : {A : Set} {n : ℕ} {b : Bin} → (ral : RAL A n b) → length ral ≡ fromBin' n b
    length=fromBin' {A} {n} {End} Nil = refl
    length=fromBin' {A} {n} {One b} (Cons₁ t ral) rewrite len-tree≡2^depth t = cong (2^ n +_) (length=fromBin' {A} {suc n} {b} ral)
    length=fromBin' {A} {n} {Zero b} (Cons₀ ral) = length=fromBin' {A} {suc n} {b} ral

    pos2Bin≤ : {m n : ℕ} (b : Bin) → (pos : Pos n b) → fromBin' m (pos2bin pos) ≤ fromBin' m b
    pos2Bin≤ {m} End ()
    pos2Bin≤ {m} (One b) (Here x) = ≤-+ {2^ m} {0} {fromBin' (suc m) b} z≤n
    pos2Bin≤ {m} (One b) (There₁ pos) = ≤-+ {2^ m} {fromBin' (suc m) (pos2bin pos)} {fromBin' (suc m) b} (pos2Bin≤ b pos)
    pos2Bin≤ {m} (Zero b) (There₀ pos) = pos2Bin≤ b pos

    suc-to-pred : {m n : ℕ} → suc m ≡ n → m ≡ pred n
    suc-to-pred {zero} {zero} ()
    suc-to-pred {zero} {suc n} refl = refl
    suc-to-pred {suc m} {zero} ()
    suc-to-pred {suc m} {2+ m} refl = refl


search-tree-cost=n : {n : ℕ} (p : Path n) → search-tree-cost' p ≡ n
search-tree-cost=n {n} Here = refl
search-tree-cost=n {suc n} (Left p) = cong suc (search-tree-cost=n {n} p)
search-tree-cost=n {suc n} (Right p) = cong suc (search-tree-cost=n {n} p)

pow2-search-tree-cost : {A : Set} {n : ℕ} {b : Bin} {pos : Pos n b} {ral : RAL A n b} → 2^ (search-tree-cost pos) ≤ length ral
pow2-search-tree-cost {A} {n} {End} {()} {ral}
pow2-search-tree-cost {A} {n} {One b} {Here p} {Cons₁ t ral} rewrite search-tree-cost=n p rewrite len-tree≡2^depth t = n≤n+m (length ral) (2^ n)
pow2-search-tree-cost {A} {n} {One b} {There₁ pos} {Cons₁ t ral} = ≤-trans (pow2-search-tree-cost {A} {suc n} {b} {pos} {ral}) (n≤m+n (T.len t) (length ral))
pow2-search-tree-cost {A} {n} {Zero b} {There₀ pos} {Cons₀ ral} = pow2-search-tree-cost {A} {suc n} {b} {pos} {ral}

cost-find-tree≡depth : {A : Set} {x : A} {n : ℕ} {p : Path n} → (t : Tree A n) → (l : LookupT n p t x) → cost-find-tree l ≡ n
cost-find-tree≡depth {A} {x} {n} {p} (Leaf x) lookup-leaf = refl
cost-find-tree≡depth {A} {x} {suc n} {Left p} (Node t _) (lookup-left l) = cong suc (cost-find-tree≡depth {A} {x} {n} {p} t l)
cost-find-tree≡depth {A} {x} {suc n} {Right p} (Node _ t) (lookup-right l) = cong suc (cost-find-tree≡depth {A} {x} {n} {p} t l)

cost-lookup≡parts : {A : Set} {x : A} {n : ℕ} {b : Bin} {pos : Pos n b} {ral : RAL A n b} (l : Lookup n b pos ral x) → cost-lookup l ≡ search-tree-cost pos + find-tree-cost pos
cost-lookup≡parts {_} {_} {_} {End} ()
cost-lookup≡parts {_} {_} {n} {One b} {Here p} {Cons₁ t ral} (lookup-here l) rewrite cost-find-tree≡depth t l rewrite search-tree-cost=n p = sym (n+0≡n n)
cost-lookup≡parts {_} {_} {n} {One b} {There₁ pos} {Cons₁ t ral} (lookup-there₁ l) = subst (suc (cost-lookup l) ≡_) (sym (+-suc (search-tree-cost pos) (find-tree-cost pos))) (cong suc (cost-lookup≡parts {_} {_} {suc n} {b} {pos} {ral} l))
cost-lookup≡parts {_} {_} {n} {Zero b} {There₀ pos} {Cons₀ ral} (lookup-there₀ l) = subst (suc (cost-lookup l) ≡_) (sym (+-suc (search-tree-cost pos) (find-tree-cost pos))) (cong suc (cost-lookup≡parts {_} {_} {suc n} {b} {pos} {ral} l))

helper-66-2 : {m n : ℕ} → m + n * suc m ≡ m + n + n * m
helper-66-2 {zero} {zero} = refl
helper-66-2 {zero} {suc n} rewrite *-comm n 1 rewrite *-comm n 0 = refl
helper-66-2 {suc m} {n} rewrite *-suc n (suc m) rewrite *-suc n m = cong suc (subst (_≡ m + n + (n + n * m)) (+-assoc m n (n + n * m)) refl)


k≤m+m≤n=>k*m≤n*n : {k m n : ℕ} → k ≤ n → m ≤ n → k * m ≤ n * n
k≤m+m≤n=>k*m≤n*n {zero} {zero} {zero} z≤n z≤n = z≤n
k≤m+m≤n=>k*m≤n*n {zero} {zero} {suc n} z≤n z≤n = z≤n
k≤m+m≤n=>k*m≤n*n {zero} {suc m} {zero} z≤n ()
k≤m+m≤n=>k*m≤n*n {zero} {suc m} {suc n} z≤n (s≤s H₂) = z≤n
k≤m+m≤n=>k*m≤n*n {suc k} {zero} {zero} () H₂
k≤m+m≤n=>k*m≤n*n {suc k} {zero} {suc n} (s≤s H₁) z≤n = subst (_≤ suc (n + n * suc n)) (*-comm zero k) z≤n
k≤m+m≤n=>k*m≤n*n {suc k} {suc m} {zero} () H₂
k≤m+m≤n=>k*m≤n*n {suc k} {suc m} {suc n} (s≤s H₁) (s≤s H₂) rewrite helper-66-2 {m} {k} rewrite helper-66-2 {n} {n} = s≤s (helper {k} {m} {n} {k * m} {n * n} H₂ H₁ (k≤m+m≤n=>k*m≤n*n {k} {m} {n} H₁ H₂))
  where
    helper : {k' m' n' l r : ℕ} → m' ≤ n' → k' ≤ n' → l ≤ r → m' + k' + l ≤ n' + n' + r
    helper {zero} {zero} {zero} {l} {r} H P G = G
    helper {zero} {zero} {suc n'} {l} {r} H P G = ≤-trans G (≤-trans (n≤1+n r) (s≤s (n≤m+n (n' + suc n') r)))
    helper {zero} {suc m'} {suc n'} {l} {r} H P G = s≤s (subst (λ z → m' + zero + l ≤ z + r) (sym (+-suc n' n')) (≤-trans (helper {zero} {m'} {n'} {l} {r} (s≤s⁻¹ H) z≤n G) (n≤1+n (n' + n' + r))))
    helper {suc k'} {zero} {suc n'} {l} {r} H P G = s≤s (subst (λ z → zero + k' + l ≤ z + r) (sym (+-suc n' n')) (≤-trans (helper {k'} {zero} {n'} {l} {r} z≤n (s≤s⁻¹ P) G) (n≤1+n (n' + n' + r))))
    helper {suc k'} {suc m'} {suc n'} {l} {r} H P G = s≤s (subst (λ z → z + l ≤ n' + suc n' + r) (sym (+-suc m' k')) (subst (λ z → suc (m' + k' + l) ≤ z + r) (sym (+-suc n' n')) (s≤s (helper {k'} {m'} {n'} {l} {r} (s≤s⁻¹ H) (s≤s⁻¹ P) (G)))))

--
-- As stated in Okasaki's paper:
--  "lookup and update take at most O(log n) time to
--  find the right tree, and then at most O(log n) time to find the right element in
--  that tree, for a total of O(log n) worst-case time."
--
-- cost-lookup ≤ 2 * log n = log (n ^ 2)
--  → 2 ^ cost-lookup ≤ n ^ 2
--
lookup-cost-upperbound : {A : Set} {x : A} {b : Bin} {pos : Pos 0 b} {ral : RAL A 0 b} {l : Lookup 0 b pos ral x} → 2^ (cost-lookup l) ≤ length ral * length ral
lookup-cost-upperbound {A} {x} {b} {pos} {ral} {l} rewrite cost-lookup≡parts l rewrite 2^[m+n]≡2^m*2^n (search-tree-cost pos) (find-tree-cost pos) = k≤m+m≤n=>k*m≤n*n {2^ (search-tree-cost pos)} {2^ (find-tree-cost pos)} {length ral} (pow2-search-tree-cost {A} {0} {b} {pos} {ral}) (pow2-find-tree-cost {A} {b} {pos} {ral})

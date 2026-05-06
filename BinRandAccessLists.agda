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

open Relation.Binary.PropositionalEquality.≡-Reasoning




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

data RCons {n : ℕ} {A : Set} : (b b' : Bin) → Tree A n → RAL A n b → RAL A n b' → Set where
  rcons-end : {t : Tree A n} →
    RCons End (One End) t Nil (Cons₁ t Nil)
  rcons-zero : {b : Bin} {t : Tree A n} {ral : RAL A (suc n) b} →
    RCons (Zero b) (One b) t (Cons₀ ral) (Cons₁ t ral)
  rcons-one : {b : Bin} {t : Tree A n} {t' : Tree A n} {ral : RAL A (suc n) b} →
    RCons b (bsucc b) (Node t t') ral (consT (Node t t') ral) → RCons (One b) (Zero (bsucc b)) t (Cons₁ t' ral) (Cons₀ (consT (Node t t') ral))

rcons-correct : {A : Set} {n : ℕ} {b : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n (bsucc b)} → RCons b (bsucc b) t ral ral' → consT t ral ≡ ral'
rcons-correct rcons-end = refl
rcons-correct rcons-zero = refl
rcons-correct (rcons-one x) = refl

cons-correct : {A : Set} {b : Bin} {x : A} {ral : RAL A 0 b} {ral' : RAL A 0 (bsucc b)} → RCons b (bsucc b) (Leaf x) ral ral' → cons x ral ≡ ral'
cons-correct rcons-end = refl
cons-correct rcons-zero = refl
cons-correct (rcons-one rcons) = refl

-- Cost-function for RCons. If we are at an empty position (which
-- could be the end), we simply insert the tree at the current
-- position at cost 1. Otherwise, we merge the inserted tree with
-- the tree (cost 1) at the current position and attempt inserting
-- at the next position.
cost-rcons : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} → RCons b b' t ral ral' → ℕ
cost-rcons rcons-end = 1
cost-rcons rcons-zero = 1
cost-rcons (rcons-one g) = 1 + cost-rcons g

credit-rcons : {n : ℕ} {A : Set} {b : Bin} → RAL A n b → ℕ
credit-rcons Nil = 0
credit-rcons (Cons₁ _ ral) = 1 + credit-rcons ral
credit-rcons (Cons₀ ral) = credit-rcons ral

instance
  rconsFunGraph : {n : ℕ} {A : Set} {b : Bin} {t : Tree A n} → FunGraph {RAL A n b} {RAL A n (bsucc b)} {consT t} (RCons {n} {A} b (bsucc b) t)
  rconsFunGraph .FunGraph.cost = cost-rcons

  rconsFunGraph .FunGraph.credit₁ = credit-rcons

  rconsFunGraph .FunGraph.credit₂ = credit-rcons
  
  rconsFunGraph .FunGraph.correct rcons-end = refl
  rconsFunGraph .FunGraph.correct rcons-zero = refl
  rconsFunGraph .FunGraph.correct (rcons-one _) = refl


amortized-cost-RCons : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons b b' t ral ral') → ℕ
amortized-cost-RCons {_} {_} {_} {_} {_} {ral} {ral'} g = cost-rcons g + credit-rcons ral' ∸ credit-rcons ral

credit-rcons≡credit-bsucc : {n : ℕ} {A : Set} {b : Bin} (ral : RAL A n b) → credit-rcons ral ≡ FGraph.credit bsuccFGraph b
credit-rcons≡credit-bsucc Nil = refl
credit-rcons≡credit-bsucc (Cons₁ x ral) = cong suc (credit-rcons≡credit-bsucc ral)
credit-rcons≡credit-bsucc (Cons₀ ral) = credit-rcons≡credit-bsucc ral

lemma-36 :
  {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons {n} {A} b b' t ral ral') →
  (g' : BSucc b b') →
  cost-rcons g ≡ FGraph.cost bsuccFGraph g'
lemma-36 {n} {A} {End} {One b'} {t} {ral} {ral'} rcons-end bsucc-end = refl
lemma-36 {n} {A} {Zero b} {One b'} {t} {ral} {ral'} rcons-zero bsucc-zero = refl
lemma-36 {n} {A} {One b} {Zero b'} {t} {Cons₁ t' ral} {Cons₀ ral'} (rcons-one g) (bsucc-one g') = cong suc (lemma-36 {suc n} {A} {b} {bsucc b} {Node t t'} {ral} g g')

amortized-cost-BSucc-≡-amortized-cost-RCons :
  {n : ℕ} {A : Set} {b b' : Bin}
  {t : Tree A n}
  {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons b b' t ral ral') → (g' : BSucc b b') →
  (amortized-cost-RCons {n} {A} {b} {b'} {t} {ral} {ral'} g) ≡ (amortized-cost {b} {b'} {BSucc} {bsuccFGraph} g')
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {End} {One End} {t} {Nil} {Cons₁ t Nil} rcons-end bsucc-end = refl
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {Zero b} {One b} {t} {Cons₀ ral} {Cons₁ t ral} rcons-zero bsucc-zero =
  begin
    amortized-cost-RCons {n} {A} {Zero b} {One b} {t} {Cons₀ ral} {Cons₁ t ral} rcons-zero
  ≡⟨⟩
    2 + credit-rcons ral ∸ credit-rcons ral
  ≡⟨ +-∸-assoc 2 {credit-rcons ral} {credit-rcons ral} (≡⇒≤ refl) ⟩
    2 + (credit-rcons ral ∸ credit-rcons ral)
  ≡⟨ cong (λ z → 2 + (z ∸ z)) (credit-rcons≡credit-bsucc ral) ⟩
    2 + (FGraph.credit bsuccFGraph b ∸ FGraph.credit bsuccFGraph b)
  ≡⟨ sym (+-∸-assoc 2 {FGraph.credit bsuccFGraph b} {FGraph.credit bsuccFGraph b} (≡⇒≤ refl)) ⟩
    2 + FGraph.credit bsuccFGraph b ∸ FGraph.credit bsuccFGraph b
  ≡⟨⟩
    amortized-cost {Zero b} {One b} {BSucc} {bsuccFGraph} bsucc-zero
  ∎
amortized-cost-BSucc-≡-amortized-cost-RCons {n} {A} {One b} {Zero b'} {t} {Cons₁ t' ral} {Cons₀ ral'} (rcons-one g) (bsucc-one g') =
  begin
    amortized-cost-RCons (rcons-one {n} {A} {b} {t} g)
  ≡⟨⟩
    1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + credit-rcons ral)
  ≡⟨ cong (λ z →  1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + z)) (credit-rcons≡credit-bsucc ral) ⟩
    1 + cost-rcons g + credit-rcons (consT (Node t t') ral) ∸ (1 + FGraph.credit bsuccFGraph b)
  ≡⟨ cong (λ z → 1 + z + credit-rcons (consT (Node t t') ral) ∸ (1 + FGraph.credit bsuccFGraph b)) (lemma-36 {suc n} {A} {b} {bsucc b} g g') ⟩
    1 + FGraph.cost bsuccFGraph g' + credit-rcons (consT (Node t t') ral) ∸ (1 + FGraph.credit bsuccFGraph b)
  ≡⟨ cong (λ z → 1 +  FGraph.cost bsuccFGraph g' + z ∸ (1 + FGraph.credit bsuccFGraph b)) (credit-rcons≡credit-bsucc (consT (Node t t') ral)) ⟩
    1 + FGraph.cost bsuccFGraph g' + FGraph.credit bsuccFGraph (bsucc b) ∸ (1 + FGraph.credit bsuccFGraph b)
  ≡⟨⟩
    amortized-cost {One b} {Zero (bsucc b)} {BSucc} {bsuccFGraph} (bsucc-one {b} g')
  ∎


amortized-cost-RCons-const : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (g : RCons b b' t ral ral') → cost-rcons g + credit-rcons ral' ≡ 2 + credit-rcons ral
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


cost-cons-≡-cost-bsucc : {n : ℕ} {A : Set} {b b' : Bin} {t : Tree A n} {ral : RAL A n b} {ral' : RAL A n b'} →
  (x : RCons b b' t ral ral') → (y : BSucc b b') → cost-rcons x ≡ FGraph.cost bsuccFGraph y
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
data RTail {n : ℕ} {A : Set} : (b b' : Bin) → RAL A n b → RAL A 0 b' → Set where
  rtail-zero : {b : Bin} {nz : NonZeroB b} {ral : RAL A (suc n) b} → RTail (Zero b) (ones (suc n) ++ bdecr b) (Cons₀ ral) (rtailT' ⦃ nz ⦄ ral)
  rtail-one : {b : Bin} {t : Tree A n} {ral : RAL A (suc n) b} → RTail (One b) (ones n ++ bdecr (One b)) (Cons₁ t ral) (rtailT' ⦃ here ⦄ (Cons₁ t ral))

rtail-correct : {A : Set} {b : Bin} {ral : RAL A 0 b} {ral' : RAL A 0 (bdecr b)} {nz : NonZeroB b} → RTail {0} {A} b (bdecr b) ral ral' → rtailT {A} {b} ⦃ nz ⦄ ral ≡ ral'
rtail-correct {A} {One b} {Cons₁ t ral} {Cons₀ ral} {here} rtail-one = refl
rtail-correct {A} {Zero b} {Cons₀ ral} {ral'} {there nz} (rtail-zero {b} {nz'} {ral}) = subst (λ z → rtailT' {0} {A} {Zero b} ⦃ there z ⦄ (Cons₀ ral) ≡ rtailT' {1} {A} {b} ⦃ nz' ⦄ ral) (sym (uniqueNonZeroB nz nz')) refl
  where
    uniqueNonZeroB : {b : Bin} → (nz : NonZeroB b) → (nz' : NonZeroB b) → nz ≡ nz'
    uniqueNonZeroB {End} () nz'
    uniqueNonZeroB {One b} here here = refl
    uniqueNonZeroB {Zero b} (there nz) (there nz') = cong there (uniqueNonZeroB {b} nz nz')


cost-tail : {A : Set} {n : ℕ} → Tree A n → ℕ
cost-tail (Leaf x) = 1
cost-tail (Node t₁ t₂) = suc (cost-tail t₁)

-- cost-rtail : {n : ℕ} {A : Set} {b b' : Bin} {ral : RAL A n b} {ral' : RAL A 0 b'} → RTail b b' ral ral' → ℕ
-- cost-rtail rtail-zero = {!   !}
-- cost-rtail rtail-one = {!   !}

credit-rtail : {n : ℕ} {A : Set} {b : Bin} {_ : NonZeroB b} → RAL A n b → ℕ
credit-rtail (Cons₁ t ral) = 0
credit-rtail {_} {_} {_} {there nz} (Cons₀ ral) = suc (credit-rtail {_} {_} {_} {nz} ral)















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

-- pred-suc-swap : {n : ℕ} → ⦃ nz : NonZero n ⦄ → suc (pred n) ≡ pred (suc n)
-- pred-suc-swap {suc n} ⦃ nz ⦄ = refl

-- pos-NonZeroB : {n : ℕ} {b : Bin} → (pos : Pos n b) → NonZeroB b
-- pos-NonZeroB (Here x) = here
-- pos-NonZeroB (There₁ pos) = here
-- pos-NonZeroB (There₀ pos) = there (pos-NonZeroB pos)

-- nonZeroB⇒NonZeroLength' : {b : Bin} → NonZeroB b → NonZero (blength (simpl b))
-- nonZeroB⇒NonZeroLength' here = record { nonZero = Data.Unit.tt }
-- nonZeroB⇒NonZeroLength' {Zero b} (there nz) rewrite NonZeroB⇒simpl-Zero-comm b (there nz) = record { nonZero = Data.Unit.tt }

-- find-tree-cost-helper-2 : {n : ℕ} {b : Bin} → ⦃ nz : NonZeroB b ⦄ (pos : Pos n b) → find-tree-cost pos ≤ pred (blength (simpl b))
-- find-tree-cost-helper-2 {n} {End} ⦃ () ⦄ pos
-- find-tree-cost-helper-2 {n} {One b} ⦃ here ⦄ (Here x) = z≤n
-- find-tree-cost-helper-2 {n} {One b} ⦃ here ⦄ (There₁ pos) rewrite sym (pred-suc-swap {blength (simpl b)} ⦃ nonZeroB⇒NonZeroLength' {b} (pos-NonZeroB pos) ⦄) = s≤s (find-tree-cost-helper-2 {suc n} {b} ⦃ pos-NonZeroB pos ⦄ pos)
-- find-tree-cost-helper-2 {n} {Zero b} ⦃ there nz ⦄ (There₀ pos) rewrite NonZeroB⇒simpl-Zero-comm b (there nz) rewrite sym (suc-pred (blength (simpl b)) ⦃ nonZeroB⇒NonZeroLength' {b} nz ⦄) = s≤s (find-tree-cost-helper-2 {suc n} {b} ⦃ nz ⦄ pos)

-- pow2-find-tree-cost-helper : {A : Set} {n : ℕ} {b : Bin} {nz : NonZeroB b} {ral : RAL A n b} → 2^ n ≤ length ral
-- pow2-find-tree-cost-helper {A} {n} {End} {()} {ral}
-- pow2-find-tree-cost-helper {A} {n} {One b} {here} {Cons₁ t ral} rewrite len-tree≡2^depth t = n≤n+m (length ral) (2^ n)
-- pow2-find-tree-cost-helper {A} {n} {Zero b} {there nz} {Cons₀ ral} = ≤-trans (n≤n+m (2^ n + zero) (2^ n)) (pow2-find-tree-cost-helper {A} {suc n} {b} {nz} {ral})

-- pow2-find-tree-cost-helper-2 : {m n k : ℕ} → n ≤ m → n ≤ k → n + n ≤ m + k
-- pow2-find-tree-cost-helper-2 {zero} {zero} {zero} z≤n z≤n = z≤n
-- pow2-find-tree-cost-helper-2 {zero} {zero} {suc k} z≤n z≤n = z≤n
-- pow2-find-tree-cost-helper-2 {zero} {suc n} {zero} () G
-- pow2-find-tree-cost-helper-2 {zero} {suc n} {suc k} () G
-- pow2-find-tree-cost-helper-2 {suc m} {zero} {zero} z≤n z≤n = z≤n
-- pow2-find-tree-cost-helper-2 {suc m} {zero} {suc k} z≤n z≤n = z≤n
-- pow2-find-tree-cost-helper-2 {suc m} {suc n} {zero} (s≤s H) ()
-- pow2-find-tree-cost-helper-2 {suc m} {suc n} {suc k} (s≤s H) (s≤s G) = s≤s (subst (_≤ m + suc k) (sym (+-suc n n)) (subst (suc (n + n) ≤_) (sym (+-suc m k)) (s≤s (pow2-find-tree-cost-helper-2 {m} {n} {k} H G))))

-- find-tree-cost<length-b : {n : ℕ} {b : Bin} → (pos : Pos n b) → find-tree-cost pos < blength (simpl b)
-- find-tree-cost<length-b {n} {End} ()
-- find-tree-cost<length-b {n} {One b} (Here x) = s≤s z≤n
-- find-tree-cost<length-b {n} {One b} (There₁ pos) = s<s (find-tree-cost<length-b {suc n} {b} pos)
-- find-tree-cost<length-b {n} {Zero b} (There₀ pos) rewrite NonZeroB⇒simpl-Zero-comm b (there (pos-NonZeroB pos)) = s<s (find-tree-cost<length-b {suc n} {b} pos)

≤-+ : {k m n : ℕ} → m ≤ n → k + m ≤ k + n
≤-+ {k} {zero} {zero} z≤n = n≤n (k + zero)
≤-+ {k} {zero} {suc n} z≤n rewrite n+0≡n k = n≤n+m (suc n) k
≤-+ {k} {suc m} {zero} ()
≤-+ {zero} {suc m} {suc n} (s≤s H) = s≤s H
≤-+ {suc k} {suc m} {suc n} (s≤s H) = s≤s (≤-+ {k} {suc m} {suc n} (s≤s⁻¹ (≤-+ H)))

-- pow2[len-ones]=fromBin' : {m n : ℕ} {b : Bin} → blength b ≡ n → fromBin' m b ≤ fromBin' m (ones n)
-- pow2[len-ones]=fromBin' {m} {n} {End} refl = z≤n
-- pow2[len-ones]=fromBin' {m} {n} {One b} refl = ≤-+ {2^ m} {fromBin' (suc m) b}
--   {fromBin' (suc m) (ones (blength b))} (pow2[len-ones]=fromBin' {suc m} {blength b} {b} refl)
-- pow2[len-ones]=fromBin' {m} {n} {Zero b} refl = ≤-trans (pow2[len-ones]=fromBin' {suc m} {blength b} {b} refl) (n≤m+n (2^ m) (fromBin' (suc m) (ones (blength b))))

-- pow2[len-ones]=fromBin : {n : ℕ} {b : Bin} → blength b ≡ n → fromBin b ≤ fromBin (ones n)
-- pow2[len-ones]=fromBin {n} {b} H = pow2[len-ones]=fromBin' {0} {n} {b} H

*2-≤ : {m n : ℕ} → m ≤ n → 2 * m ≤ 2 * n
*2-≤ {zero} {zero} z≤n = z≤n
*2-≤ {zero} {suc n} z≤n = z≤n
*2-≤ {suc m} {zero} ()
*2-≤ {suc m} {suc n} (s≤s H) rewrite +-suc m (m + zero) rewrite +-suc n (n + zero) = s<s (s<s (*2-≤ {m} {n} H))

pow2-≤ : {m n : ℕ} → m ≤ n → 2^ m ≤ 2^ n
pow2-≤ {zero} {zero} z≤n = s≤s z≤n
pow2-≤ {zero} {suc n} z≤n with 2^n≡suc-m {n}
... | _ , P rewrite P = s≤s z≤n
pow2-≤ {suc m} {zero} ()
pow2-≤ {suc m} {suc n} (s≤s H) = *2-≤ {2^ m} {2^ n} (pow2-≤ {m} {n} H)

-- fromBin-ones' : {m n : ℕ} → 2^ m + fromBin' m (ones n) ≡ 2^ (m + n)
-- fromBin-ones' {zero} {zero} = refl
-- fromBin-ones' {zero} {suc n} = fromBin-ones' {1} {n}
-- fromBin-ones' {suc m} {zero} rewrite n+0≡n m rewrite n+0≡n (2^ m + (2^ m + 0)) = refl
-- fromBin-ones' {suc m} {suc n} =
--   begin
--     2^ (suc m) + fromBin' (suc m) (ones (suc n))
--   ≡⟨⟩
--     2^ (suc m) + (2^ (suc m) + fromBin' (2+ m) (ones n))
--   ≡⟨ sym (+-assoc (2^ (suc m)) (2^ (suc m)) (fromBin' (2+ m) (ones n))) ⟩
--     2^ (suc m) + 2^ (suc m) + fromBin' (2+ m) (ones n)
--   ≡⟨ subst (λ z → z + fromBin' (2+ m) (ones n) ≡ 2 * 2^ (suc m) + fromBin' (2+ m) (ones n)) (sym (2^n+2^n≡2^[suc-n] {suc m})) refl ⟩
--     2^ (2+ m) + fromBin' (2+ m) (ones n)
--   ≡⟨ fromBin-ones' {2+ m} {n} ⟩
--     2^ (2+ m + n)
--   ≡⟨ subst (λ z → 2^ z ≡ 2^ (suc m + suc n)) (+-suc (suc m) n) refl ⟩
--     2^ (suc m + suc n)
--   ∎
--     where
--       2^n+2^n≡2^[suc-n] : {n : ℕ} → 2^ n + 2^ n ≡ 2^ (suc n)
--       2^n+2^n≡2^[suc-n] {zero} = refl
--       2^n+2^n≡2^[suc-n] {suc n} = subst (λ z → 2^ n + z + (2^ n + z) ≡ 2^ n + z + (2^ n + z + zero)) (sym (n+0≡n (2^ n)))
--         (subst (λ z → 2^ n + 2^ n + (2^ n + 2^ n) ≡ 2^ n + 2^ n + z) (sym (n+0≡n (2^ n + 2^ n))) refl)

-- fromBin-ones : {n : ℕ} → fromBin (ones n) ≡ pred (2^ n)
-- fromBin-ones {0} = refl
-- fromBin-ones {suc n} =
--   begin
--     fromBin (ones (suc n))
--   ≡⟨ sym (suc-pred (fromBin (ones (suc n))) ⦃ record { nonZero = Data.Unit.tt } ⦄) ⟩
--     suc (pred (fromBin (ones (suc n))))
--   ≡⟨ pred-suc-swap {fromBin (ones (suc n))} ⦃ record { nonZero = Data.Unit.tt } ⦄ ⟩
--     pred (suc (fromBin (ones (suc n))))
--   ≡⟨ cong pred (fromBin-ones' {0} {suc n}) ⟩
--     pred (2^ (suc n))
--   ∎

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

fromBin-zeros-one : {n : ℕ} → fromBin (zeros n ++ One End) ≡ 2^ n
fromBin-zeros-one {n} = fromBin-zeros-one' {0} {n}


-- fromBin-zeros-one≤fromBin-helper : {b : Bin} {nz : NonZeroB b} → (H : blength (simpl b) ≡ 0) → ⊥
-- fromBin-zeros-one≤fromBin-helper {Zero b} {nz} H rewrite NonZeroB⇒simpl-Zero-comm b nz with H
-- ... | ()

-- simpl-absurd : {b : Bin} → blength (simpl (Zero b)) ≡ 1 → ⊥
-- simpl-absurd {Zero b} H with simpl (Zero b)
-- simpl-absurd {Zero b} H | End with H
-- simpl-absurd {Zero b} H | End | ()
-- simpl-absurd {Zero b} H | One b' with H
-- simpl-absurd {Zero b} H | One b' | ()
-- simpl-absurd {Zero b} H | Zero b' with H
-- simpl-absurd {Zero b} H | Zero b' | ()

-- fromBin-zeros-one≤fromBin' : {m n : ℕ} {b : Bin} → blength (simpl b) ≡ suc n → fromBin' m (zeros n ++ One End) ≤ fromBin' m b
-- fromBin-zeros-one≤fromBin' {m} {zero} {One End} H = n≤n (2^ m + 0)
-- fromBin-zeros-one≤fromBin' {m} {zero} {One (Zero End)} H = n≤n (2^ m + 0)
-- fromBin-zeros-one≤fromBin' {m} {zero} {One (Zero (Zero b))} H with simpl-Zero=NonZeroB-or-End b
-- fromBin-zeros-one≤fromBin' {m} {zero} {One (Zero (Zero b))} H | inj₁ (fst , snd) rewrite fst with H
-- fromBin-zeros-one≤fromBin' {m} {zero} {One (Zero (Zero b))} H | inj₁ (fst , snd) | ()
-- fromBin-zeros-one≤fromBin' {m} {zero} {One (Zero (Zero b))} H | inj₂ y rewrite y rewrite n+0≡n (2^ m) = n≤n+m (fromBin' (2+ (suc m)) b) (2^ m)
-- fromBin-zeros-one≤fromBin' {m} {zero} {Zero b} H = ⊥-elim (simpl-absurd {b} H)
-- fromBin-zeros-one≤fromBin' {m} {suc n} {One b} H = ≤-trans (fromBin-zeros-one≤fromBin' {suc m} {n} {b} (cong pred H)) (n≤m+n (2^ m) (fromBin' (suc m) b))
-- fromBin-zeros-one≤fromBin' {m} {suc n} {Zero b} H = fromBin-zeros-one≤fromBin' {suc m} {n} {b} (go H)
--   where
--     go : blength (simpl (Zero b)) ≡ 2+ n → blength (simpl b) ≡ suc n
--     go H with simpl b
--     ... | One w = cong pred H
--     ... | Zero w = cong pred H

-- fromBin-zeros-one≤fromBin : {n : ℕ} {b : Bin} → blength (simpl b) ≡ suc n → fromBin (zeros n ++ One End) ≤ fromBin b
-- fromBin-zeros-one≤fromBin {n} {b} H = fromBin-zeros-one≤fromBin' {0} {n} {b} H

pos2bin : {n : ℕ} {b : Bin} → (pos : Pos n b) → Bin
pos2bin (Here x) = One End
pos2bin (There₀ pos) = Zero (pos2bin pos)
pos2bin (There₁ pos) = One (pos2bin pos)

-- nonZero-pos2bin : {n : ℕ} {b : Bin} → (pos : Pos n b) → NonZero (blength (pos2bin pos))
-- nonZero-pos2bin {n} {End} ()
-- nonZero-pos2bin {n} {One b} (Here x) = record { nonZero = Data.Unit.tt }
-- nonZero-pos2bin {n} {One b} (There₁ pos) = record { nonZero = Data.Unit.tt }
-- nonZero-pos2bin {n} {Zero b} (There₀ pos) = record { nonZero = Data.Unit.tt }

find-tree-cost=length-pos2bin : {n : ℕ} {b : Bin} → (pos : Pos n b) → suc (find-tree-cost pos) ≡ blength (pos2bin pos)
find-tree-cost=length-pos2bin (Here _) = refl
find-tree-cost=length-pos2bin (There₀ pos) = cong suc (find-tree-cost=length-pos2bin pos)
find-tree-cost=length-pos2bin (There₁ pos) = cong suc (find-tree-cost=length-pos2bin pos)

suc-to-pred : {m n : ℕ} → suc m ≡ n → m ≡ pred n
suc-to-pred {zero} {zero} ()
suc-to-pred {zero} {suc n} refl = refl
suc-to-pred {suc m} {zero} ()
suc-to-pred {suc m} {2+ m} refl = refl


-- nonZeroB-fromBin-min : {n : ℕ} {b : Bin} {nz : NonZeroB b} → 2^ (suc n) ≤ fromBin' (suc n) b
-- nonZeroB-fromBin-min {n} {End} {()}
-- nonZeroB-fromBin-min {n} {One b} {here} = n≤n+m (fromBin' (2+ n) b) (2^ (suc n))
-- nonZeroB-fromBin-min {n} {Zero b} {there nz} = ≤-trans (n≤n+m (1 * (2^ n + 1 * 2^ n)) (2^ (suc n))) (nonZeroB-fromBin-min {suc n} {b} {nz})

2^-length=zeros-one : {b : Bin} → 2^ (blength b) ≡ fromBin (zeros (blength b) ++ One End)
2^-length=zeros-one {b} rewrite sym (fromBin-zeros-one {blength b}) = refl

-- nonZeroB-pos2bin : {n : ℕ} {b : Bin} → (pos : Pos n b) → NonZeroB (pos2bin (pos))
-- nonZeroB-pos2bin {n} {End} ()
-- nonZeroB-pos2bin {n} {One b} (Here x) = here
-- nonZeroB-pos2bin {n} {One b} (There₁ pos) = here
-- nonZeroB-pos2bin {n} {Zero b} (There₀ pos) = there (nonZeroB-pos2bin pos)

-- helper-100 : {n : ℕ} {b : Bin} → (pos : Pos (suc n) b) → blength (simpl (pos2bin (There₀ pos))) ≡ suc (blength (pos2bin pos))
-- helper-100 {n} {End} ()
-- helper-100 {n} {One b} (Here x) = refl
-- helper-100 {n} {One b} (There₁ pos) = cong suc (subst (λ z → blength z ≡ suc (blength (pos2bin pos))) (NonZeroB⇒simpl-Zero-comm (pos2bin pos) (nonZeroB-pos2bin (There₀ pos))) (helper-100 {suc n} {b} pos))
-- helper-100 {n} {Zero b} (There₀ pos) = subst (λ z → blength z ≡ 2+ (blength (pos2bin pos))) (sym (NonZeroB⇒simpl-Zero-comm (Zero (pos2bin pos)) (there (there (nonZeroB-pos2bin pos))))) (cong suc (helper-100 pos))

helper-101' : {k l m n : ℕ} → k ≤ l → m ≤ n → k + m ≤ l + n
helper-101' {zero} {l} {zero} {n} H G = z≤n
helper-101' {zero} {l} {suc m} {n} H G = ≤-trans G (n≤m+n l n)
helper-101' {suc k} {l} {zero} {n} H G rewrite n+0≡n k = ≤-trans H (n≤n+m n l)
helper-101' {suc k} {suc l} {suc m} {suc n} (s≤s H) (s≤s G) rewrite +-suc k m rewrite +-suc l n = s<s (s<s (helper-101' {k} {l} {m} {n} H G))

helper-101 : {m n : ℕ} {b : Bin} → (H : m ≤ n) → fromBin' m b ≤ fromBin' n b
helper-101 {zero} {zero} {b} z≤n = n≤n (fromBin' zero b)
helper-101 {zero} {suc n} {End} z≤n = z≤n
helper-101 {zero} {suc n} {One b} z≤n with 2^n≡suc-m {suc n}
... | n' , P rewrite P = s<s (≤-trans (helper-101 {1} {2+ n} {b} (s≤s z≤n)) (n≤m+n n' (fromBin' (2+ n) b)))
helper-101 {zero} {suc n} {Zero b} z≤n = helper-101 {1} {2+ n} {b} (s≤s z≤n)
helper-101 {suc m} {zero} {b} ()
helper-101 {suc m} {suc n} {End} (s≤s H) = z≤n
helper-101 {suc m} {suc n} {One b} (s≤s H) = helper-101' {2^ (suc m)} {2^ (suc n)} {fromBin' (2+ m) b} {fromBin' (2+ n) b} (pow2-≤ {suc m} {suc n} (s<s H)) (helper-101 {2+ m} {2+ n} {b} (s<s (s<s H)))
helper-101 {suc m} {suc n} {Zero b} (s≤s H) = helper-101 {2+ m} {2+ n} {b} (s<s (s<s H))

-- min-fromBin' : {n : ℕ} {b : Bin} {nz : NonZeroB b} → 2^ n ≤ fromBin' n b
-- min-fromBin' {zero} {End} {()}
-- min-fromBin' {zero} {One b} {here} = s≤s z≤n
-- min-fromBin' {zero} {Zero b} {there nz} = ≤-trans (s≤s z≤n) (min-fromBin' {1} {b} {nz})
-- min-fromBin' {suc n} {End} {()}
-- min-fromBin' {suc n} {One b} {here} = n≤n+m (fromBin' (2+ n) b) (2^ (suc n))
-- min-fromBin' {suc n} {Zero b} {there nz} = ≤-trans (n≤n+m (1 * (2^ n + 1 * 2^ n)) (2^ n + (2^ n + zero))) (min-fromBin' {2+ n} {b} {nz})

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

pos2Bin≤ : {m n : ℕ} {b : Bin} → (pos : Pos n b) → fromBin' m (pos2bin pos) ≤ fromBin' m b
pos2Bin≤ {m} {n} {End} ()
pos2Bin≤ {m} {n} {One b} (Here x) = ≤-+ {2^ m} {0} {fromBin' (suc m) b} z≤n
pos2Bin≤ {m} {n} {One b} (There₁ pos) = ≤-+ {2^ m} {fromBin' (suc m) (pos2bin pos)} {fromBin' (suc m) b} (pos2Bin≤ {suc m} {suc n} {b} pos)
pos2Bin≤ {m} {n} {Zero b} (There₀ pos) = pos2Bin≤ {suc m} {suc n} {b} pos

pow2-find-tree-cost : {A : Set} {b : Bin} {pos : Pos 0 b} {ral : RAL A 0 b} → 2^ (find-tree-cost pos) ≤ length ral
pow2-find-tree-cost {A} {b} {pos} {ral} =
  subst (λ z → 2^ z ≤ length ral) (sym (suc-to-pred (find-tree-cost=length-pos2bin pos))) (subst (2^ (pred (blength (pos2bin pos))) ≤_) (sym (length=fromBin' ral)) (≤-trans (pow2-find-tree-cost-helper-4 pos) (pos2Bin≤ {0} {0} {b} pos)))
  where
    length=fromBin' : {A : Set} {n : ℕ} {b : Bin} → (ral : RAL A n b) → length ral ≡ fromBin' n b
    length=fromBin' {A} {n} {End} Nil = refl
    length=fromBin' {A} {n} {One b} (Cons₁ t ral) rewrite len-tree≡2^depth t = cong (2^ n +_) (length=fromBin' {A} {suc n} {b} ral)
    length=fromBin' {A} {n} {Zero b} (Cons₀ ral) = length=fromBin' {A} {suc n} {b} ral


search-tree-cost=n : {n : ℕ} (p : Path n) → search-tree-cost' p ≡ n
search-tree-cost=n {n} Here = refl
search-tree-cost=n {suc n} (Left p) = cong suc (search-tree-cost=n {n} p)
search-tree-cost=n {suc n} (Right p) = cong suc (search-tree-cost=n {n} p)

-- find-tree-cost=search-tree-cost : {n : ℕ} {b : Bin} (pos : Pos n b) → find-tree-cost pos + n ≡ search-tree-cost pos
-- find-tree-cost=search-tree-cost {n} {End} ()
-- find-tree-cost=search-tree-cost {n} {One b} (Here p) rewrite search-tree-cost=n p = refl
-- find-tree-cost=search-tree-cost {n} {One b} (There₁ pos) = subst (_≡ search-tree-cost pos) (+-suc (find-tree-cost pos) n) (find-tree-cost=search-tree-cost pos)
-- find-tree-cost=search-tree-cost {n} {Zero b} (There₀ pos) = subst (_≡ search-tree-cost pos) (+-suc (find-tree-cost pos) n) (find-tree-cost=search-tree-cost pos)

pow2-search-tree-cost : {A : Set} {n : ℕ} {b : Bin} {pos : Pos n b} {ral : RAL A n b} → 2^ (search-tree-cost pos) ≤ length ral
pow2-search-tree-cost {A} {n} {End} {()} {ral}
pow2-search-tree-cost {A} {n} {One b} {Here p} {Cons₁ t ral} rewrite search-tree-cost=n p rewrite len-tree≡2^depth t = n≤n+m (length ral) (2^ n)
pow2-search-tree-cost {A} {n} {One b} {There₁ pos} {Cons₁ t ral} = ≤-trans (pow2-search-tree-cost {A} {suc n} {b} {pos} {ral}) (n≤m+n (T.len t) (length ral))
pow2-search-tree-cost {A} {n} {Zero b} {There₀ pos} {Cons₀ ral} = pow2-search-tree-cost {A} {suc n} {b} {pos} {ral}

-- helper-50-2 : {m n : ℕ} → m ≤ n → 2 * m ≤ m + n
-- helper-50-2 {zero} {zero} H = H
-- helper-50-2 {zero} {suc n} H = H
-- helper-50-2 {suc m} {suc n} H = s≤s (subst (_≤ m + suc n) (sym (+-suc m (m + 0))) (subst (suc (m + (m + 0)) ≤_) (sym (+-suc m n)) (s≤s (helper-50-2 {m} {n} (s≤s⁻¹ H)))))


-- helper-62 : {m n : ℕ} → m ≤ n → 2 * m ≤ 2 * n
-- helper-62 {zero} {zero} z≤n = z≤n
-- helper-62 {zero} {suc n} z≤n = z≤n
-- helper-62 {suc m} {zero} ()
-- helper-62 {suc m} {suc n} (s≤s H) = s≤s (subst (_≤ n + suc (n + zero)) (sym (+-suc m (m + zero))) (subst (suc (m + (m + zero)) ≤_) (sym (+-suc n (n + zero))) (s≤s (helper-62 {m} {n} H))))

-- helper-63 : {m n : ℕ} → m ≤ n → 2^ m ≤ 2^ n
-- helper-63 {zero} {zero} z≤n = s≤s z≤n
-- helper-63 {zero} {suc n} z≤n with 2^n≡suc-m {n}
-- ... | n' , P rewrite P = s≤s z≤n
-- helper-63 {suc m} {zero} ()
-- helper-63 {suc m} {suc n} (s≤s H) = helper-62 {2^ m} {2^ n} (helper-63 {m} {n} H)

cost-find-tree≡depth : {A : Set} {x : A} {n : ℕ} {p : Path n} → (t : Tree A n) → (l : LookupT n p t x) → cost-find-tree l ≡ n
cost-find-tree≡depth {A} {x} {n} {p} (Leaf x) lookup-leaf = refl
cost-find-tree≡depth {A} {x} {suc n} {Left p} (Node t _) (lookup-left l) = cong suc (cost-find-tree≡depth {A} {x} {n} {p} t l)
cost-find-tree≡depth {A} {x} {suc n} {Right p} (Node _ t) (lookup-right l) = cong suc (cost-find-tree≡depth {A} {x} {n} {p} t l)

helper-64 : {A : Set} {x : A} {n : ℕ} {b : Bin} {pos : Pos n b} {ral : RAL A n b} (l : Lookup n b pos ral x) → cost-lookup l ≡ search-tree-cost pos + find-tree-cost pos
helper-64 {_} {_} {_} {End} ()
helper-64 {_} {_} {n} {One b} {Here p} {Cons₁ t ral} (lookup-here l) rewrite cost-find-tree≡depth t l rewrite search-tree-cost=n p = sym (n+0≡n n)
helper-64 {_} {_} {n} {One b} {There₁ pos} {Cons₁ t ral} (lookup-there₁ l) = subst (suc (cost-lookup l) ≡_) (sym (+-suc (search-tree-cost pos) (find-tree-cost pos))) (cong suc (helper-64 {_} {_} {suc n} {b} {pos} {ral} l))
helper-64 {_} {_} {n} {Zero b} {There₀ pos} {Cons₀ ral} (lookup-there₀ l) = subst (suc (cost-lookup l) ≡_) (sym (+-suc (search-tree-cost pos) (find-tree-cost pos))) (cong suc (helper-64 {_} {_} {suc n} {b} {pos} {ral} l))

-- helper-66-1 : {k m n : ℕ} → k ≤ n → k + m ≤ n + m
-- helper-66-1 {zero} {zero} {zero} z≤n = z≤n
-- helper-66-1 {zero} {zero} {suc n} z≤n = z≤n
-- helper-66-1 {zero} {suc m} {zero} z≤n = helper-66-1 (s≤s z≤n)
-- helper-66-1 {zero} {suc m} {suc n} z≤n = s≤s (subst (m ≤_) (sym (+-suc n m)) (≤-trans (n≤1+n m) (s≤s (n≤m+n n m))))
-- helper-66-1 {suc k} {zero} {zero} ()
-- helper-66-1 {suc k} {zero} {suc n} (s≤s H) rewrite n+0≡n k rewrite n+0≡n n = s≤s H
-- helper-66-1 {suc k} {suc m} {zero} ()
-- helper-66-1 {suc k} {suc m} {suc n} (s≤s H) rewrite +-suc k m rewrite +-suc n m = s≤s (s≤s (helper-66-1 H))

helper-66-2 : {m n : ℕ} → m + n * suc m ≡ m + n + n * m
helper-66-2 {zero} {zero} = refl
helper-66-2 {zero} {suc n} rewrite *-comm n 1 rewrite *-comm n 0 = refl
helper-66-2 {suc m} {n} rewrite *-suc n (suc m) rewrite *-suc n m = cong suc (subst (_≡ m + n + (n + n * m)) (+-assoc m n (n + n * m)) refl)

helper-66-3 : {k m n l r : ℕ} → m ≤ n → k ≤ n → l ≤ r → m + k + l ≤ n + n + r
helper-66-3 {zero} {zero} {zero} {l} {r} H P G = G
helper-66-3 {zero} {zero} {suc n} {l} {r} H P G = ≤-trans G (≤-trans (n≤1+n r) (s≤s (n≤m+n (n + suc n) r)))
helper-66-3 {zero} {suc m} {suc n} {l} {r} H P G = s≤s (subst (λ z → m + zero + l ≤ z + r) (sym (+-suc n n)) (≤-trans (helper-66-3 {zero} {m} {n} {l} {r} (s≤s⁻¹ H) z≤n G) (n≤1+n (n + n + r))))
helper-66-3 {suc k} {zero} {suc n} {l} {r} H P G = s≤s (subst (λ z → zero + k + l ≤ z + r) (sym (+-suc n n)) (≤-trans (helper-66-3 {k} {zero} {n} {l} {r} z≤n (s≤s⁻¹ P) G) (n≤1+n (n + n + r))))
helper-66-3 {suc k} {suc m} {suc n} {l} {r} H P G = s≤s (subst (λ z → z + l ≤ n + suc n + r) (sym (+-suc m k)) (subst (λ z → suc (m + k + l) ≤ z + r) (sym (+-suc n n)) (s≤s (helper-66-3 {k} {m} {n} {l} {r} (s≤s⁻¹ H) (s≤s⁻¹ P) (G)))))

helper-66 : {k m n : ℕ} → k ≤ n → m ≤ n → k * m ≤ n * n
helper-66 {zero} {zero} {zero} z≤n z≤n = z≤n
helper-66 {zero} {zero} {suc n} z≤n z≤n = z≤n
helper-66 {zero} {suc m} {zero} z≤n ()
helper-66 {zero} {suc m} {suc n} z≤n (s≤s H₂) = z≤n
helper-66 {suc k} {zero} {zero} () H₂
helper-66 {suc k} {zero} {suc n} (s≤s H₁) z≤n = subst (_≤ suc (n + n * suc n)) (*-comm zero k) z≤n
helper-66 {suc k} {suc m} {zero} () H₂
helper-66 {suc k} {suc m} {suc n} (s≤s H₁) (s≤s H₂) rewrite helper-66-2 {m} {k} rewrite helper-66-2 {n} {n} = s≤s (helper-66-3 {k} {m} {n} {k * m} {n * n} H₂ H₁ (helper-66 {k} {m} {n} H₁ H₂))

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
lookup-cost-upperbound {A} {x} {b} {pos} {ral} {l} rewrite helper-64 l rewrite 2^[m+n]≡2^m*2^n (search-tree-cost pos) (find-tree-cost pos) = helper-66 {2^ (search-tree-cost pos)} {2^ (find-tree-cost pos)} {length ral} (pow2-search-tree-cost {A} {0} {b} {pos} {ral}) (pow2-find-tree-cost {A} {b} {pos} {ral})




-- data VRAL A n : ℕ → Bin → Set where
--   VNil : VRAL A n 0 End
--   VCons₁ : {b : Bin} → Tree A n → VRAL A (suc n) (length b) b → VRAL A n (suc (length b)) (One b)
--   VCons₀ : {b : Bin} → VRAL A (suc n) (length b) b → VRAL A n (suc (length b)) (Zero b)

---------------------------------
-- HRAL
---------------------------------

-- data U : Set where
--   nat : U

-- Val : U → Set
-- Val nat = ℕ

-- variable
--   u : U

-- data HTree : Tree U n → Set where
--   HLeaf : Val u → HTree (Leaf u)
--   HNode : {us vs : Tree U n} → HTree us → HTree vs → HTree (Node us vs)

-- data HPath : Tree U n → U → Set where
--   HHere : HPath (Leaf u) u
--   HLeft : {us vs : Tree U n} → HPath us u → HPath (Node us vs) u
--   HRight : {us vs : Tree U n} → HPath vs u → HPath (Node us vs) u

-- lookup-htree : {t : Tree U n} → HTree t → HPath t u → Val u
-- lookup-htree = {!   !}

-- data HRAL : RAL U n b → Set where
--   HNil : HRAL Nil
--   HCons₁ : {t : Tree U n} {ral : RAL U (suc n) b} → HTree t → HRAL ral → HRAL (Cons₁ t ral)
--   HCons₀ : {ral : RAL U (suc n) b} → HRAL ral → HRAL (Cons₀ ral)

-- data HPos : RAL U n b → U → Set where
--   HHere : {t : Tree U n} {ral : RAL U (suc n) b} → HPath t u → HPos (Cons₁ t ral) u
--   HThere₀ : {ral : RAL U (suc n) b} → HPos ral u → HPos (Cons₀ ral) u
--   HThere₁ : {t : Tree U n} {ral : RAL U (suc n) b} → HPos ral u → HPos (Cons₁ t ral) u

-- lookup-hral : {ral : RAL U n b} → HRAL ral → HPos ral u → Val u
-- lookup-hral (HCons₁ t hral) (HHere tp) = lookup-htree t tp
-- lookup-hral (HCons₀ hral) (HThere₀ p) = lookup-hral hral p
-- lookup-hral (HCons₁ x hral) (HThere₁ p) = lookup-hral hral p

-- cons-hral : (x : Val u) → HRAL ral → HRAL (cons u ral)
-- cons-hral x r = consT (HLeaf x) r
--   where
--     consT : HTree t → HRAL ral → HRAL (RAL.consTreetral)
--     consT t HNil
--     = HCons1 tHNil
--     consT t (HCons1 t’hral) = HCons0 (consT(HNodett’)hral)
--     consT t (HCons0 hral) = HCons1 thral

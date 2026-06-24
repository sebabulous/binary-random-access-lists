module Bitvectors where

open import Data.Nat
open import Data.Unit using (⊤)
open import Data.Empty using (⊥ ; ⊥-elim)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Properties
open import Data.Maybe
open import Data.Product
open import Data.Sum
open import Data.Nat.DivMod
open import Data.Nat.DivMod.Core
  using (divₕ-extractAcc)
open import Agda.Builtin.Nat using (mod-helper ; div-helper)
open import Data.Fin using (Fin ; zero ; suc ; toℕ)
open import Data.Fin.Properties using (toℕ-inject₁)
open import Pow2

open Relation.Binary.PropositionalEquality.≡-Reasoning


x≡suc-n⇒x≢0 : {x r₁ : ℕ} → x ≡ suc r₁ → x ≡ 0 → ⊥
x≡suc-n⇒x≢0 x x₁ = 0≢1+n (subst (0 ≡_) x (sym x₁))

toBinFuel-preserved : {n m : ℕ} → n ≤ m → (div-helper 0 1 n 0) ≤ m
toBinFuel-preserved {n} {m} x = s≤s⁻¹ (≤-trans (m/n<m (suc n) 2 (s≤s (s≤s z≤n))) (s≤s x))

toBinFuel-preserved' : {n m₁ : ℕ} → suc n ≤ m₁ → suc (div-helper 0 1 n 0) ≤ m₁
toBinFuel-preserved' {n} {m₁} x = ≤-trans (m/n<m (suc n) 2 (s≤s (s≤s z≤n))) x


-- -- Generalization of the amortized-cost equality. Any instance of
-- -- FunGraph for which the cost and credit functions are equal have
-- -- the same amortized complexity.
-- record FunGraph {A B : Set} {f : A → B} (G : A → B → Set) : Set where
--   field
--     cost : {a : A} {b : B} → G a b → ℕ
--     credit₁ : A → ℕ
--     credit₂ : B → ℕ
--     correct : {a : A} {b : B} → G a b → f a ≡ b

-- amortized-cost-FunGraph : {A B : Set} {f : A → B} {G : A → B → Set} ⦃ inst : FunGraph {A} {B} {f} G ⦄ → (a : A) → (b : B) → (g : G a b) → ℕ
-- amortized-cost-FunGraph ⦃ inst ⦄ a b g = FunGraph.cost inst g + FunGraph.credit₂ inst b ∸ FunGraph.credit₁ inst a

-- amortized-cost-eq :
--   {A₁ B₁ A₂ B₂ : Set}
--   {f₁ : A₁ → B₁} {f₂ : A₂ → B₂}
--   {G₁ : A₁ → B₁ → Set} {G₂ : A₂ → B₂ → Set}
--   ⦃ inst₁ : FunGraph {A₁} {B₁} {f₁} G₁ ⦄ ⦃ inst₂ : FunGraph {A₂} {B₂} {f₂} G₂ ⦄ →
--   (a₁ : A₁) → (b₁ : B₁) → (a₂ : A₂) → (b₂ : B₂) →
--   (g₁ : G₁ a₁ b₁) (g₂ : G₂ a₂ b₂) →
--   (pCost : FunGraph.cost inst₁ g₁ ≡ FunGraph.cost inst₂ g₂) →
--   (p : FunGraph.credit₁ inst₁ a₁ ≡ FunGraph.credit₁ inst₂ a₂) →
--   (p' : FunGraph.credit₂ inst₁ b₁ ≡ FunGraph.credit₂ inst₂ b₂) →
--   amortized-cost-FunGraph {A₁} {B₁} {f₁} {G₁} ⦃ inst₁ ⦄ a₁ b₁ g₁ ≡ amortized-cost-FunGraph {A₂} {B₂} {f₂} {G₂} ⦃ inst₂ ⦄ a₂ b₂ g₂
-- amortized-cost-eq {A₁} {B₁} {A₂} {B₂} {f₁} {f₂} {G₁} {G₂} ⦃ inst₁ ⦄ ⦃ inst₂ ⦄ a₁ b₁ a₂ b₂ g₁ g₂ pCost p p' =
--   begin
--     FunGraph.cost inst₁ g₁ + FunGraph.credit₂ inst₁ b₁ ∸ FunGraph.credit₁ inst₁ a₁
--   ≡⟨ cong (λ z → z + FunGraph.credit₂ inst₁ b₁ ∸ FunGraph.credit₁ inst₁ a₁) pCost ⟩
--     FunGraph.cost inst₂ g₂ + FunGraph.credit₂ inst₁ b₁ ∸ FunGraph.credit₁ inst₁ a₁
--   ≡⟨ cong ((λ z → FunGraph.cost inst₂ g₂ + z ∸ FunGraph.credit₁ inst₁ a₁)) p' ⟩
--     FunGraph.cost inst₂ g₂ + FunGraph.credit₂ inst₂ b₂ ∸ FunGraph.credit₁ inst₁ a₁
--   ≡⟨ cong (λ z → FunGraph.cost inst₂ g₂ + FunGraph.credit₂ inst₂ b₂ ∸ z) p ⟩
--     FunGraph.cost inst₂ g₂ + FunGraph.credit₂ inst₂ b₂ ∸ FunGraph.credit₁ inst₂ a₂
--   ∎




data Bin : Set where
  End : Bin
  One : Bin → Bin
  Zero : Bin → Bin

-- increment a Bin
bsucc : Bin → Bin
bsucc End = One End
bsucc (One b) = Zero (bsucc b)
bsucc (Zero b) = One b

-- decrement a Bin
bdecr : Bin → Bin
bdecr End = End
bdecr (Zero b) = One (bdecr b)
bdecr (One b) = Zero b

-- Number of bits in a Bin
len : Bin → ℕ
len End = 0
len (One b) = 1 + len b
len (Zero b) = 1 + len b

len-bdecr : (b : Bin) → len b ≡ len (bdecr b)
len-bdecr End = refl
len-bdecr (One b) = refl
len-bdecr (Zero b) = cong suc (len-bdecr b)

-- sub : (b b' : Bin) → len b ≡ len b' → Bin
-- sub End End H = End
-- sub (One b) (One b') H = Zero (sub b b' (suc-injective H))
-- sub (One b) (Zero b') H = One (sub b b' (suc-injective H))
-- sub (Zero b) (One b') H = One (sub (bdecr b) b' (subst (len (bdecr b) ≡_) (suc-injective H) (sym (len-bdecr b))))
-- sub (Zero b) (Zero b') H = Zero (sub b b' (suc-injective H))

sub : (b b' : Bin) → Bin
sub End End = End
sub End (One b') = One (sub End b')
sub End (Zero b') = Zero (sub End b')
sub (One b) End = One (sub b End)
sub (One b) (One b') = Zero (sub b b')
sub (One b) (Zero b') = One (sub b b')
sub (Zero b) End = Zero (sub b End)
sub (Zero b) (One b') = One (sub (bdecr b) b')
sub (Zero b) (Zero b') = Zero (sub b b')

tail : (b : Bin) → ⦃ nz : NonZero (len b) ⦄ → Bin
tail (One b) ⦃ nz ⦄ = b
tail (Zero b) ⦃ nz ⦄ = b

_++_ : (b b' : Bin) → Bin
End ++ b' = b'
One b ++ b' = One (b ++ b')
Zero b ++ b' = Zero (b ++ b')

-- Bin of n ones
ones : (n : ℕ) → Bin
ones zero = End
ones (suc n) = One (ones n)

len-ones : {n : ℕ} → len (ones n) ≡ n
len-ones {zero} = refl
len-ones {suc n} = cong suc (len-ones {n})

-- Bin of n zeros
zeros : (n : ℕ) → Bin
zeros zero = End
zeros (suc n) = Zero (zeros n)

-- Remove trailing zeros from Bin
simpl : (b : Bin) → Bin
simpl End = End
simpl (One b) = One (simpl b)
simpl (Zero b) with simpl b
... | End = End
... | One b' = Zero (One b')
... | Zero b' = Zero (Zero b')


















--
-- Convert ℕ → Bin and Bin → ℕ
--

toBin' : ℕ → ℕ → Bin
toBin' zero    _ = End
toBin' _    zero = End
toBin' m (suc fuel) with m % 2
... | zero  = Zero (toBin' (m / 2) fuel)
... | _     = One (toBin' (m / 2) fuel)

toBin : ℕ → Bin
toBin n = toBin' n n

fromBin' : ℕ → Bin → ℕ
fromBin' n End = 0
fromBin' n (One b) = (2^ n) + fromBin' (suc n) b
fromBin' n (Zero b) = fromBin' (suc n) b

fromBin : Bin → ℕ
fromBin b = fromBin' 0 b

-------------------
-------------------




-- Correctness of fromBin and toBin:
--
-- fromBin (bsucc b) ≡ suc (fromBin b)
-- toBin (suc n) ≡ bsucc (toBin n)
-- 

fromBin-bsucc-≡-pow2+fromBin : {n : ℕ} {b : Bin} → fromBin' n (bsucc b) ≡ 2^ n + fromBin' n b
fromBin-bsucc-≡-pow2+fromBin {zero} {End} = refl
fromBin-bsucc-≡-pow2+fromBin {zero} {One b} = fromBin-bsucc-≡-pow2+fromBin {1} {b}
fromBin-bsucc-≡-pow2+fromBin {zero} {Zero b} = refl
fromBin-bsucc-≡-pow2+fromBin {suc n} {End} = refl
fromBin-bsucc-≡-pow2+fromBin {suc n} {One b} =
  subst (_≡ 2^ n + (2^ n + zero) + (2^ n + (2^ n + zero) + fromBin' (2+ n) b)) (sym (fromBin-bsucc-≡-pow2+fromBin {2 + n} {b}))
    (subst (λ z → 2^ n + z + (2^ n + z + zero) + fromBin' (2+ n) b ≡ 2^ n + z + (2^ n + z + fromBin' (2+ n) b)) (sym (n+0≡n (2^ n)))
      (subst (λ z → 2^ n + 2^ n + z + fromBin' (2+ n) b ≡ 2^ n + 2^ n + (2^ n + 2^ n + fromBin' (2+ n) b)) (sym (n+0≡n (2^ n + 2^ n)))
        (+-assoc (2^ n + 2^ n) (2^ n + 2^ n) (fromBin' (2+ n) b))))
fromBin-bsucc-≡-pow2+fromBin {suc n} {Zero b} = refl

fromBin-bsucc≡-suc-fromBin : {b : Bin} → fromBin (bsucc b) ≡ suc (fromBin b)
fromBin-bsucc≡-suc-fromBin {End} = refl
fromBin-bsucc≡-suc-fromBin {Zero b} = refl
fromBin-bsucc≡-suc-fromBin {One b} =
  begin
    fromBin (bsucc (One b))
  ≡⟨⟩
    fromBin' 1 (bsucc b)
  ≡⟨ fromBin-bsucc-≡-pow2+fromBin {1} {b} ⟩
    suc (1 + fromBin' 1 b)
  ≡⟨⟩
    suc (fromBin (One b))
  ∎



--
-- The accumulator of `fromBin` determines the value
--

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




--
-- The following lemmas cover that
-- * n % 2 is either 1 or 0,
-- * n % 2 = 0 if n is even, and
-- * n % 2 = 1 if n is odd
--

n%2≡0∨1 : ∀ n → (n % 2 ≡ 0) ⊎ (n % 2 ≡ 1)
n%2≡0∨1 n with n % 2 | m%n<n n 2
... | zero | s≤s H = inj₁ refl
... | suc zero | s≤s (s≤s H) = inj₂ refl

suc-n%2 : ∀ n → suc n % 2 ≡ (n % 2 + 1) % 2
suc-n%2 n = begin
    suc n % 2
  ≡⟨ cong (_% 2) (sym (+-comm n 1)) ⟩
    (n + 1) % 2
  ≡⟨ %-distribˡ-+ n 1 2 ⟩
    (n % 2 + 1 % 2) % 2
  ≡⟨⟩
    (n % 2 + 1) % 2
  ∎

n%2≡0⇒suc-n%2≡1 : {n : ℕ} → n % 2 ≡ 0 → suc n % 2 ≡ 1
n%2≡0⇒suc-n%2≡1 {zero} x = refl
n%2≡0⇒suc-n%2≡1 {suc n} x = %-pred-≡0 {n} {2} x

n%2≡1⇒suc-n%2≡0 : {n : ℕ} → n % 2 ≡ 1 → suc n % 2 ≡ 0
n%2≡1⇒suc-n%2≡0 {n} P =
  begin
    suc n % 2
  ≡⟨ suc-n%2 n ⟩
    (n % 2 + 1) % 2
  ≡⟨ cong (λ z → (z + 1) % 2) P ⟩
    0
  ∎

n%2≡0⇒pred-n%2≡1 : {n : ℕ} → suc n % 2 ≡ 0 → n % 2 ≡ 1
n%2≡0⇒pred-n%2≡1 {zero} ()
n%2≡0⇒pred-n%2≡1 {suc n} H with n % 2 in eq
... | w = n%2≡0⇒suc-n%2≡1 {n} (subst (n % 2 ≡_) H eq)

2*suc-n≡2+2*n : {n : ℕ} → 2 * suc n ≡ 2 + 2 * n
2*suc-n≡2+2*n {zero} = refl
2*suc-n≡2+2*n {suc n} = cong 2+ (
  begin
    n + 2+ (n + 0)
  ≡⟨ +-suc n (suc (n + 0)) ⟩
    suc n + suc (n + 0)
  ∎)




--
-- The exact amount of fuel is not relevant as long as we have enough.
--
toBin≡toBin' : {n n₁ n₂ : ℕ} → (P₁ : n₁ ≥ n) → (P₂ : n₂ ≥ n) → toBin' n n₁ ≡ toBin' n n₂
toBin≡toBin' {zero} {n₁} {n₂} P₁ P₂ = refl
toBin≡toBin' {suc n} {suc n₁} {suc n₂} P₁ P₂ with suc n % 2 | n%2≡0∨1 (suc n) | n%2≡0⇒suc-n%2≡1 {n} | n%2≡1⇒suc-n%2≡0 {n}
toBin≡toBin' {suc n} {suc n₁} {suc n₂} P₁ P₂ | zero | R | H₁ | H₂ with m/n<m (suc n) 2 (s≤s (s≤s z≤n))
toBin≡toBin' {suc n} {suc n₁} {suc n₂} P₁ P₂ | zero | R | H₁ | H₂ | Q = cong Zero (toBin≡toBin' {div-helper 0 1 n 0} {n₁} {n₂} (≤-trans (s≤s⁻¹ Q) (s≤s⁻¹ P₁)) (≤-trans (s≤s⁻¹ Q) (s≤s⁻¹ P₂)))
toBin≡toBin' {suc n} {suc n₁} {suc n₂} P₁ P₂ | suc zero | inj₂ y | H₁ | H₂ with m/n<m (suc n) 2 (s≤s (s≤s z≤n))
toBin≡toBin' {suc n} {suc n₁} {suc n₂} P₁ P₂ | suc zero | inj₂ y | H₁ | H₂ | Q = cong One (toBin≡toBin' {div-helper 0 1 n 0} {n₁} {n₂} (≤-trans (s≤s⁻¹ Q) (s≤s⁻¹ P₁)) (≤-trans (s≤s⁻¹ Q) (s≤s⁻¹ P₂)))


--
-- Helper (see below)
--
toBin-suc≡bsucc-toBin' : {n m₁ m₂ : ℕ} → {P₁ : suc n ≤ m₁} → {P₂ : n ≤ m₂} → toBin' (suc n) m₁ ≡ bsucc (toBin' n m₂)
toBin-suc≡bsucc-toBin' {zero} {suc m₁} {m₂} {P₁} {P₂} = refl
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} with n%2≡1⇒suc-n%2≡0 {n} | n%2≡0⇒suc-n%2≡1 {n} | n%2≡0∨1 n | n % 2 in eq₁
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | R₁ | r₁ with n%2≡0∨1 (suc n) | suc n % 2 in eq₂
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | R₁ | zero | R₂ | zero with H₂ eq₁
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | R₁ | zero | R₂ | zero | ()
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₁ x | zero | inj₁ x₁ | suc r₂ = ⊥-elim (x≡suc-n⇒x≢0 eq₂ x₁)
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₁ x | zero | inj₂ y | suc zero =
  cong Zero (subst (λ z → toBin' z m₁ ≡ bsucc (toBin' (suc n / 2) m₂)) (sym (go {0} {n} eq₁)) (toBin-suc≡bsucc-toBin' {suc n / 2} {m₁} {m₂} {toBinFuel-preserved' P₁} {≤-trans (s≤s⁻¹ (m/n<m (suc n) 2 (s≤s (s≤s z≤n)))) P₂}))
  where
    go : {k n : ℕ} → n % 2 ≡ 0 → div-helper (suc k) 1 n 1 ≡ suc (div-helper k 1 n 0)
    go {k} {zero} x = refl
    go {k} {2+ n} x = go {suc k} {n} x
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₁ x | zero | inj₂ y | 2+ r₂ with H₂ eq₁
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₁ x | zero | inj₂ y | 2+ r₂ | ()
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₂ y | zero | R₂ | suc r₂ = ⊥-elim (x≡suc-n⇒x≢0 y eq₁)
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₁ x | suc r₂ | R₂ | zero = ⊥-elim (x≡suc-n⇒x≢0 eq₁ x)
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₂ y | suc zero | inj₁ x | zero =
  cong One (subst (λ z → toBin' z m₁ ≡ toBin' (div-helper 0 1 n 0) m₂) (sym (go {0} {n} y)) (toBin≡toBin' {div-helper 0 1 n 0} {m₁} {m₂} (≤-trans (m/n≤m (suc n) 2) P₁) (≤-trans (s≤s⁻¹ (m/n<m (suc n) 2 (s≤s (s≤s z≤n)))) P₂)))
  where
    go : {k n : ℕ} → n % 2 ≡ 1 → div-helper (suc k) 1 n 1 ≡ div-helper k 1 n 0
    go {k} {suc zero} x = refl
    go {k} {2+ n} x = go {suc k} {n} x
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₂ y | 2+ r₂ | inj₁ x | zero rewrite y with eq₁
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₂ y | 2+ r₂ | inj₁ x | zero | ()
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₂ y | suc r₂ | inj₂ y₁ | zero = ⊥-elim (x≡suc-n⇒x≢0 y₁ eq₂)
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₁ x | suc r₁ | R₂ | suc r₂ = ⊥-elim (x≡suc-n⇒x≢0 eq₁ x)
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₂ y | suc r₁ | R₂ | suc r₂ with H₁ y
toBin-suc≡bsucc-toBin' {suc n} {suc m₁} {suc m₂} {s≤s P₁} {s≤s P₂} | H₁ | H₂ | inj₂ y | suc r₁ | R₂ | suc r₂ | ()

--
-- This links `suc` on ℕ to `bsucc` on Bin.
--
toBin-suc≡bsucc-toBin : {n : ℕ} → toBin (suc n) ≡ bsucc (toBin n)
toBin-suc≡bsucc-toBin {n} = toBin-suc≡bsucc-toBin' {n} {suc n} {n} {n≤n (suc n)} {n≤n n}









-- NonZero for binary numbers
data NonZeroB : Bin → Set where
  here : {b : Bin} → NonZeroB (One b)
  there : {b : Bin} → NonZeroB b → NonZeroB (Zero b)



simpl-zero=End : (b : Bin) → simpl (Zero b) ≡ End → simpl b ≡ End
simpl-zero=End End H = H
simpl-zero=End (Zero b) H with simpl (Zero b)
... | End = H

NonZeroB⇒simpl-Zero-comm : (b : Bin) → NonZeroB (Zero b) -> simpl (Zero b) ≡ Zero (simpl b)
NonZeroB⇒simpl-Zero-comm (One b) (there H) = cong Zero (cong One refl)
NonZeroB⇒simpl-Zero-comm (Zero b) (there (there H)) with simpl b in eq
... | One b' = refl
... | Zero b' = refl
... | End = ⊥-elim (absurd H eq)
  where
    absurd : {b : Bin} → NonZeroB b → simpl b ≡ End → ⊥
    absurd {End} () H
    absurd {Zero b} (there nz) H = absurd {b} nz (simpl-zero=End b H)





simpl-helper-2 : (b b' : Bin) → simpl b ≡ One b' → ∃ λ b'' → b ≡ One b''
simpl-helper-2 (One b) b' H = b , refl
simpl-helper-2 (Zero b) b' H with simpl b
... | End = ⊥-elim (absurd H)
  where
    absurd : End ≡ One b' → ⊥
    absurd = λ ()
... | One x = ⊥-elim (absurd H)
  where
    absurd : Zero (One x) ≡ One b' → ⊥
    absurd = λ ()
... | Zero x = ⊥-elim (absurd H)
  where
    absurd : Zero (Zero x) ≡ One b' → ⊥
    absurd = λ ()

-- ??
-- simpl-Zero=NonZeroB-or-End : (b : Bin) → (simpl (Zero b) ≡ Zero (simpl b) × NonZeroB b) ⊎ simpl (Zero b) ≡ End
-- simpl-Zero=NonZeroB-or-End End = inj₂ refl
-- simpl-Zero=NonZeroB-or-End (One b) = inj₁ (refl , here)
-- simpl-Zero=NonZeroB-or-End (Zero b) with simpl b in eq
-- simpl-Zero=NonZeroB-or-End (Zero b) | End = inj₂ refl
-- simpl-Zero=NonZeroB-or-End (Zero b) | One b' with simpl-helper-2 b b' eq
-- simpl-Zero=NonZeroB-or-End (Zero b) | One b' | b'' , P rewrite P = inj₁ (refl , there here)
-- simpl-Zero=NonZeroB-or-End (Zero b) | Zero b' with simpl-Zero=NonZeroB-or-End b
-- simpl-Zero=NonZeroB-or-End (Zero b) | Zero b' | inj₁ x = inj₁ (refl , there (x .proj₂))
-- simpl-Zero=NonZeroB-or-End (Zero b) | Zero b' | inj₂ y rewrite eq = ⊥-elim (absurd y)
--   where
--     absurd : Zero (Zero b') ≡ End → ⊥
--     absurd ()

bdecr-bsucc : {b : Bin} → simpl (bdecr (bsucc b)) ≡ simpl b
bdecr-bsucc {End} = refl
bdecr-bsucc {One b} = cong One (bdecr-bsucc {b})
bdecr-bsucc {Zero b} = refl

-- Performing integer division on any nat greater than 2 returns a number greater than 0.
NonZero/2 : (n : ℕ) → NonZero (2+ n / 2)
NonZero/2 n rewrite divₕ-extractAcc 1 1 n 1 = record { nonZero = Data.Unit.tt }





--------------------------------------
--------------------------------------
toBin=simpl'-helper : {n m : ℕ} → m ≥ n → NonZero n → NonZeroB (toBin' n m)
toBin=simpl'-helper {suc zero} {suc zero} H P = here
toBin=simpl'-helper {2+ n} {suc zero} (s≤s ()) P
toBin=simpl'-helper {suc zero} {2+ m} H P = here
toBin=simpl'-helper {2+ n} {suc m} H P with 2+ n % 2
... | zero = there (toBin=simpl'-helper {2+ n / 2} {m} (toBinFuel-preserved {suc n} {m} (s≤s⁻¹ H)) (NonZero/2 n))
... | suc n' = here

toBin=simpl' : {n m m' : ℕ} → m ≥ n → m' ≥ n → toBin' n m ≡ simpl (toBin' n m')
toBin=simpl' {zero} {m} {m'} H₁ H₂ = refl
toBin=simpl' {suc zero} {suc m} {suc m'} H₁ H₂ = refl
toBin=simpl' {2+ n} {suc m} {suc m'} H₁ H₂ with 2+ n % 2
toBin=simpl' {2+ n} {suc m} {suc m'} H₁ H₂ | zero with toBin=simpl'-helper {2+ n / 2} {m} (toBinFuel-preserved (s≤s⁻¹ H₁)) (NonZero/2 n)
toBin=simpl' {2+ n} {suc m} {suc m'} H₁ H₂ | zero | w rewrite divₕ-extractAcc 1 1 n 1 rewrite toBin≡toBin' {suc (n / 2)} {m} {m'} (≤-trans (s≤s (m/n≤m n 2)) (s≤s⁻¹ H₁)) (≤-trans (s≤s (m/n≤m n 2)) (s≤s⁻¹ H₂)) rewrite NonZeroB⇒simpl-Zero-comm (toBin' (suc (n / 2)) m') (there w) =
  cong Zero (toBin=simpl' {suc (n / 2)} {m'} {m'} (≤-trans (s≤s (m/n≤m n 2)) (s≤s⁻¹ H₂)) (≤-trans (s≤s (m/n≤m n 2)) (s≤s⁻¹ H₂)))
toBin=simpl' {2+ n} {suc m} {suc m'} H₁ H₂ | suc n' = cong One (toBin=simpl' {2+ n / 2} {m} {m'} (toBinFuel-preserved {suc n} {m} (s≤s⁻¹ H₁)) (toBinFuel-preserved {suc n} {m'} (s≤s⁻¹ H₂)))

-- Converting a number to binary always returns a simplified Bin
toBin=simpl : {n : ℕ} → toBin n ≡ simpl (toBin n)
toBin=simpl {n} = toBin=simpl' {n} (n≤n n) (n≤n n)




--------------------------------------
--------------------------------------
toBin-pred₀-helper : {n : ℕ} {b : Bin} → toBin n ≡ b → toBin n ≡ simpl b
toBin-pred₀-helper {n} {b} H rewrite (sym H) = toBin=simpl {n}

-- If converting a NonZero nat to binary returs a Bin starting with Zero,
-- then converting the predecessor of that nat returns a Bin starting with One.
toBin-pred₀ : (n : ℕ) → (b : Bin) → ⦃ _ : NonZero n ⦄ → toBin n ≡ Zero b → toBin (pred n) ≡ simpl (One (bdecr b))
toBin-pred₀ (suc n) End H with toBin-pred₀-helper {suc n} {Zero End} H
... | w rewrite w = ⊥-elim (absurd H)
  where
    absurd : End ≡ Zero End → ⊥
    absurd ()
toBin-pred₀ (suc n) (One b) H rewrite toBin-suc≡bsucc-toBin {n} =
  begin
    toBin' n n
  ≡⟨ toBin=simpl {n} ⟩
    simpl (toBin' n n)
  ≡⟨ sym (bdecr-bsucc {toBin n}) ⟩
    simpl (bdecr (bsucc (toBin' n n)))
  ≡⟨ subst (λ z → simpl (bdecr z) ≡ simpl (bdecr (Zero (One b)))) (sym H) refl ⟩
    simpl (bdecr (Zero (One b)))
  ∎
toBin-pred₀ (suc n) (Zero b) H rewrite toBin-suc≡bsucc-toBin {n} =
  begin
    toBin' n n
  ≡⟨ toBin=simpl {n} ⟩
    simpl (toBin' n n)
  ≡⟨ sym (bdecr-bsucc {toBin n}) ⟩
    simpl (bdecr (bsucc (toBin' n n)))
  ≡⟨ subst (λ z → simpl (bdecr z) ≡ simpl (bdecr (Zero (Zero b)))) (sym H) refl ⟩
    simpl (bdecr (Zero (Zero b)))
  ∎

































-- Function graph for bsucc
--
-- I redefined BSucc, it now enforces correctness in b
-- Note that correctness is also proven in the FunGraph instance below
--
data BSucc : Bin → Bin → Set where
  bsucc-end : BSucc End (One End)
  bsucc-zero : {b : Bin} → BSucc (Zero b) (One b)
  -- bsucc-one : {b b' : Bin} → BSucc b b' → BSucc (One b) (Zero b')
  bsucc-one : {b : Bin} → BSucc b (bsucc b) → BSucc (One b) (Zero (bsucc b))

bsucc-cost : {b b' : Bin} → BSucc b b' → ℕ
bsucc-cost bsucc-end = 1
bsucc-cost bsucc-zero = 1
bsucc-cost (bsucc-one g) = 1 + bsucc-cost g

bsucc-credit : Bin → ℕ
bsucc-credit End = 0
bsucc-credit (One b) = 1 + bsucc-credit b
bsucc-credit (Zero b) = bsucc-credit b

bsucc-amortized-cost : {b b' : Bin} → (g : BSucc b b') → ℕ
bsucc-amortized-cost {b} {b'} g = bsucc-cost g + bsucc-credit b' ∸ bsucc-credit b



-- bsucc worst case
bsucc-cost-max : {b b' : Bin} → (g : BSucc b b') → bsucc-cost g ≤ suc (len b)
bsucc-cost-max bsucc-end = s≤s z≤n
bsucc-cost-max bsucc-zero = s≤s z≤n
bsucc-cost-max (bsucc-one g) = s≤s (bsucc-cost-max g)



-- Function graph for bdecr
data BDecr : Bin → Bin → Set where
  bdecr-end : BDecr End End
  bdecr-zero : {b : Bin} → BDecr b (bdecr b) → BDecr (Zero b) (One (bdecr b))
  bdecr-one : {b : Bin} → BDecr (One b) (Zero b)

bdecr-cost : {b b' : Bin} → BDecr b b' → ℕ
bdecr-cost bdecr-end = 1
bdecr-cost (bdecr-zero g) = 1 + bdecr-cost g
bdecr-cost bdecr-one = 1

bdecr-credit : Bin → ℕ
bdecr-credit End = 0
bdecr-credit (One b) = bdecr-credit b
bdecr-credit (Zero b) = 1 + bdecr-credit b

bdecr-amortized-cost : {b b' : Bin} → BDecr b b' → ℕ
bdecr-amortized-cost {b} {b'} g = bdecr-cost g + bdecr-credit b' ∸ bdecr-credit b




-- Proof by moving (bsucc-credit b) to the right hand side.
amortized-cost-const : {b b' : Bin} → (g : BSucc b b') → bsucc-cost g + bsucc-credit b' ≡ 2 + bsucc-credit b
amortized-cost-const bsucc-end = refl
amortized-cost-const bsucc-zero = refl
amortized-cost-const (bsucc-one {b} g) = begin
    bsucc-cost (bsucc-one g) + bsucc-credit (Zero (bsucc b))
  ≡⟨⟩
    (1 + bsucc-cost g) + bsucc-credit (bsucc b)
  ≡⟨ +-assoc 1 (bsucc-cost g) (bsucc-credit (bsucc b)) ⟩
    1 + (bsucc-cost g + bsucc-credit (bsucc b))
  ≡⟨ cong suc (amortized-cost-const g) ⟩
    1 + (2 + bsucc-credit b)
  ≡⟨⟩
    2 + bsucc-credit (One b)
  ∎













-- Generalization of the amortized-cost equality. Any instance of
-- FGraph for which the cost and credit functions are equal have
-- the same amortized complexity.
-- record FGraph (G : Bin → Bin → Set) : Set where
--   field
--     cost : {b b' : Bin} → G b b' → ℕ
--     credit : Bin → ℕ

-- amortized-cost : {b b' : Bin} {G : Bin → Bin → Set} {inst : FGraph G} → (g : G b b') → ℕ
-- amortized-cost {b} {b'} {G} {inst} g = FGraph.cost inst g + FGraph.credit inst b' ∸ FGraph.credit inst b

-- instance
--   bsuccFGraph : FGraph BSucc

--   bsuccFGraph .FGraph.cost bsucc-end = 1
--   bsuccFGraph .FGraph.cost bsucc-zero = 1
--   bsuccFGraph .FGraph.cost (bsucc-one g) = 1 + FGraph.cost bsuccFGraph g

--   bsuccFGraph .FGraph.credit End = 0
--   bsuccFGraph .FGraph.credit (One b) = 1 + FGraph.credit bsuccFGraph b
--   bsuccFGraph .FGraph.credit (Zero b) = FGraph.credit bsuccFGraph b

-- bsucc-amortized-cost-bound   : {b b' : Bin} → (g : BSucc b b') → amortized-cost {b} {b'} {BSucc} {bsuccFGraph} g ≡ 2
-- bsucc-amortized-cost-bound {b} {b'} bsucc-end = refl
-- bsucc-amortized-cost-bound {b} {b'} bsucc-zero = begin
--     amortized-cost {b} {b'} {BSucc} {bsuccFGraph} bsucc-zero
--   ≡⟨⟩
--     2 + FGraph.credit bsuccFGraph b ∸ FGraph.credit bsuccFGraph b
--   ≡⟨ +-∸-assoc 2 {FGraph.credit bsuccFGraph b} {FGraph.credit bsuccFGraph b} (≡⇒≤ refl) ⟩
--     2 + (FGraph.credit bsuccFGraph b ∸ FGraph.credit bsuccFGraph b)
--   ≡⟨ cong (λ z → 2 + z) (n∸n≡0 (FGraph.credit bsuccFGraph b)) ⟩
--     2
--   ∎
-- bsucc-amortized-cost-bound (bsucc-one {b} g) = begin
--     amortized-cost {One b} {Zero (bsucc b)} {BSucc} {bsuccFGraph} (bsucc-one g)
--   ≡⟨⟩
--     FGraph.cost bsuccFGraph g + FGraph.credit bsuccFGraph (bsucc b) ∸ FGraph.credit bsuccFGraph b
--   ≡⟨ bsucc-amortized-cost-bound g ⟩
--     2
--   ∎

-- instance
--   bdecrFGraph : FGraph BDecr
  
--   bdecrFGraph .FGraph.cost bdecr-end = 1
--   bdecrFGraph .FGraph.cost (bdecr-zero g) = 1 + FGraph.cost bdecrFGraph g
--   bdecrFGraph .FGraph.cost bdecr-one = 1
  
--   bdecrFGraph .FGraph.credit End = 0
--   bdecrFGraph .FGraph.credit (One b) = FGraph.credit bdecrFGraph b
--   bdecrFGraph .FGraph.credit (Zero b) = 1 + FGraph.credit bdecrFGraph b

-- bdecr-amortized-cost-bound : {b b' : Bin} → (g : BDecr b b') → amortized-cost {b} {b'} {BDecr} {bdecrFGraph} g ≤ 2
-- bdecr-amortized-cost-bound bdecr-end = s≤s z≤n
-- bdecr-amortized-cost-bound (bdecr-zero g) = bdecr-amortized-cost-bound g
-- bdecr-amortized-cost-bound {b} bdecr-one = ≡⇒≤ (
--   begin
--     amortized-cost {One b} {Zero b} {BDecr} {bdecrFGraph} bdecr-one
--   ≡⟨⟩
--     2 + FGraph.credit bdecrFGraph b ∸ FGraph.credit bdecrFGraph b
--   ≡⟨ +-∸-assoc 2 {FGraph.credit bdecrFGraph b} {FGraph.credit bdecrFGraph b} (≡⇒≤ refl) ⟩
--     2 + (FGraph.credit bdecrFGraph b ∸ FGraph.credit bdecrFGraph b)
--   ≡⟨ cong (λ z → 2 + z) (n∸n≡0 (FGraph.credit bdecrFGraph b)) ⟩
--     2
--   ∎)




-- A different approach, not worked out yet
-- record FunGraph {A B : Set} {f : A → B} (G : A → B → Set) : Set where
--   field
--     cost : {a : A} {b : B} → G a b → ℕ
--     credit₁ : A → ℕ
--     credit₂ : B → ℕ
--     correct : {a : A} {b : B} → G a b → f a ≡ b

-- amortized-cost-FunGraph : {A B : Set} {f : A → B} {G : A → B → Set} ⦃ inst : FunGraph {A} {B} {f} G ⦄ → (a : A) → (b : B) → (g : G a b) → ℕ
-- amortized-cost-FunGraph ⦃ inst ⦄ a b g = FunGraph.cost inst g + FunGraph.credit₂ inst b ∸ FunGraph.credit₁ inst a

-- amortized-cost-eq :
--   {A₁ B₁ A₂ B₂ : Set}
--   {f₁ : A₁ → B₁} {f₂ : A₂ → B₂}
--   {G₁ : A₁ → B₁ → Set} {G₂ : A₂ → B₂ → Set}
--   ⦃ inst₁ : FunGraph {A₁} {B₁} {f₁} G₁ ⦄ ⦃ inst₂ : FunGraph {A₂} {B₂} {f₂} G₂ ⦄ →
--   (a₁ : A₁) → (b₁ : B₁) → (a₂ : A₂) → (b₂ : B₂) →
--   (g₁ : G₁ a₁ b₁) (g₂ : G₂ a₂ b₂) →
--   (pCost : FunGraph.cost inst₁ g₁ ≡ FunGraph.cost inst₂ g₂) →
--   (p : FunGraph.credit₁ inst₁ a₁ ≡ FunGraph.credit₁ inst₂ a₂) →
--   (p' : FunGraph.credit₂ inst₁ b₁ ≡ FunGraph.credit₂ inst₂ b₂) →
--   amortized-cost-FunGraph {A₁} {B₁} {f₁} {G₁} ⦃ inst₁ ⦄ a₁ b₁ g₁ ≡ amortized-cost-FunGraph {A₂} {B₂} {f₂} {G₂} ⦃ inst₂ ⦄ a₂ b₂ g₂
-- amortized-cost-eq {A₁} {B₁} {A₂} {B₂} {f₁} {f₂} {G₁} {G₂} ⦃ inst₁ ⦄ ⦃ inst₂ ⦄ a₁ b₁ a₂ b₂ g₁ g₂ pCost p p' =
--   begin
--     FunGraph.cost inst₁ g₁ + FunGraph.credit₂ inst₁ b₁ ∸ FunGraph.credit₁ inst₁ a₁
--   ≡⟨ cong (λ z → z + FunGraph.credit₂ inst₁ b₁ ∸ FunGraph.credit₁ inst₁ a₁) pCost ⟩
--     FunGraph.cost inst₂ g₂ + FunGraph.credit₂ inst₁ b₁ ∸ FunGraph.credit₁ inst₁ a₁
--   ≡⟨ cong ((λ z → FunGraph.cost inst₂ g₂ + z ∸ FunGraph.credit₁ inst₁ a₁)) p' ⟩
--     FunGraph.cost inst₂ g₂ + FunGraph.credit₂ inst₂ b₂ ∸ FunGraph.credit₁ inst₁ a₁
--   ≡⟨ cong (λ z → FunGraph.cost inst₂ g₂ + FunGraph.credit₂ inst₂ b₂ ∸ z) p ⟩
--     FunGraph.cost inst₂ g₂ + FunGraph.credit₂ inst₂ b₂ ∸ FunGraph.credit₁ inst₂ a₂
--   ∎

-- instance
--   bsuccFunGraph : FunGraph {Bin} {Bin} {bsucc} BSucc
--   bsuccFunGraph .FunGraph.cost = bsucc-cost

--   bsuccFunGraph .FunGraph.credit₁ = bsucc-credit

--   bsuccFunGraph .FunGraph.credit₂ = bsucc-credit

--   bsuccFunGraph .FunGraph.correct bsucc-end = refl
--   bsuccFunGraph .FunGraph.correct bsucc-zero = refl
--   bsuccFunGraph .FunGraph.correct (bsucc-one _) = refl

-- instance
--   bdecrFunGraph : FunGraph {Bin} {Bin} {bdecr} BDecr
  
--   bdecrFunGraph .FunGraph.cost = bdecr-cost
  
--   bdecrFunGraph .FunGraph.credit₁ = bdecr-credit
  
--   bdecrFunGraph .FunGraph.credit₂ = bdecr-credit
  
--   bdecrFunGraph .FunGraph.correct bdecr-end = refl
--   bdecrFunGraph .FunGraph.correct (bdecr-zero _) = refl
--   bdecrFunGraph .FunGraph.correct bdecr-one = refl
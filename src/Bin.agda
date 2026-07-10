open import Data.Nat
open import Data.Unit using (⊤)
open import Data.Empty using (⊥ ; ⊥-elim)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Properties
open import Data.Product
open import Data.Sum
open import Data.Nat.DivMod
open import Data.Nat.DivMod.Core
  using (divₕ-extractAcc)
open import Agda.Builtin.Nat using (mod-helper ; div-helper)

open import Helpers






-- 
-- Definition of a binary number, starting at the least significant bit
-- 
-- 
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
-- 
-- NOTE: Just like `pred`, `bdecr` does not modify a Bin that is already zero.
bdecr : Bin → Bin
bdecr End = End
-- bdecr (Zero b) = One (bdecr b)
bdecr (Zero b) with bdecr b
... | End = End
... | b' = One b'
bdecr (One b) = Zero b

-- Number of bits in a Bin
binLength : Bin → ℕ
binLength End = 0
binLength (One b) = 1 + binLength b
binLength (Zero b) = 1 + binLength b

sub : (b b' : Bin) → Bin
sub End End = End
sub End (One b') = End
sub End (Zero b') = End
sub (One b) End = One (sub b End)
sub (One b) (One b') = Zero (sub b b')
sub (One b) (Zero b') = One (sub b b')
sub (Zero b) End = Zero (sub b End)
sub (Zero b) (One b') = One (sub (bdecr b) b')
sub (Zero b) (Zero b') = Zero (sub b b')

tail : (b : Bin) → ⦃ nz : NonZero (binLength b) ⦄ → Bin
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

-- Bin of n zeros
zeros : (n : ℕ) → Bin
zeros zero = End
zeros (suc n) = Zero (zeros n)

countLeadingZeros : (b : Bin) → ℕ
countLeadingZeros End = 0
countLeadingZeros (One b) = 0
countLeadingZeros (Zero b) = suc (countLeadingZeros b)

countZeros : (b : Bin) → ℕ
countZeros End = 0
countZeros (One b) = countZeros b
countZeros (Zero b) = suc (countZeros b)

countZeros-++ : (b b' : Bin) → countZeros (b ++ b') ≡ countZeros b + countZeros b'
countZeros-++ End b' = refl
countZeros-++ (One b) b' = countZeros-++ b b'
countZeros-++ (Zero b) b' = cong suc (countZeros-++ b b')

-- Remove trailing zeros from Bin
simpl : (b : Bin) → Bin
simpl End = End
simpl (One b) = One (simpl b)
simpl (Zero b) with simpl b
... | End = End
... | One b' = Zero (One b')
... | Zero b' = Zero (Zero b')

simpl-++ : (b b' : Bin) → simpl b' ≡ End → simpl (b ++ b') ≡ simpl b
simpl-++ End b' H = H
simpl-++ (One b) b' H = cong One (simpl-++ b b' H)
simpl-++ (Zero b) b' H rewrite simpl-++ b b' H = refl

++-End : (b : Bin) → b ++ End ≡ b
++-End End = refl
++-End (Zero b) = cong Zero (++-End b)
++-End (One b) = cong One (++-End b)



--
-- Conversion:
-- * ℕ → Bin
-- * Bin → ℕ
--

-- 
-- This helper functions uses 'fuel' to convince Agda that it always terminates.
-- The fuel does not affect the outcome of the function as long as there is
-- enough (specifically `log m`, where `m` is the number begin converted).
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

-- 
-- Trivially, `ones n` has length `n`
-- 
-- 
len-ones : {n : ℕ} → binLength (ones n) ≡ n
len-ones {zero} = refl
len-ones {suc n} = cong suc (len-ones {n})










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
  where open Relation.Binary.PropositionalEquality.≡-Reasoning



--
-- The accumulator of `fromBin` determines the value.
-- This essentially says that adding zeros to a number increases it.
--

fromBin-index-≤ : {m n : ℕ} {b : Bin} → (H : m ≤ n) → fromBin' m b ≤ fromBin' n b
fromBin-index-≤ {zero} {zero} {b} z≤n = n≤n (fromBin' zero b)
fromBin-index-≤ {zero} {suc n} {End} z≤n = z≤n
fromBin-index-≤ {zero} {suc n} {One b} z≤n with 2^n≡suc-m {suc n}
... | n' , P rewrite P = s<s (≤-trans (fromBin-index-≤ {1} {2+ n} {b} (s≤s z≤n)) (n≤m+n n' (fromBin' (2+ n) b)))
fromBin-index-≤ {zero} {suc n} {Zero b} z≤n = fromBin-index-≤ {1} {2+ n} {b} (s≤s z≤n)
fromBin-index-≤ {suc m} {zero} {b} ()
fromBin-index-≤ {suc m} {suc n} {End} (s≤s H) = z≤n
fromBin-index-≤ {suc m} {suc n} {One b} (s≤s H) = m≤n→k≤l→k+m≤l+n (2^ (suc m)) (2^ (suc n)) (fromBin' (2+ m) b) (fromBin' (2+ n) b) (fromBin-index-≤ {2+ m} {2+ n} {b} (s<s (s<s H))) (pow2-≤ {suc m} {suc n} (s<s H))
fromBin-index-≤ {suc m} {suc n} {Zero b} (s≤s H) = fromBin-index-≤ {2+ m} {2+ n} {b} (s<s (s<s H))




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

    toBinFuel-preserved' : {n m₁ : ℕ} → suc n ≤ m₁ → suc (div-helper 0 1 n 0) ≤ m₁
    toBinFuel-preserved' {n} {m₁} x = ≤-trans (m/n<m (suc n) 2 (s≤s (s≤s z≤n))) x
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
-- Correctness of `toBin`. Incrementing before or after conversion does not affect the outcome.
-- This links `suc` on ℕ to `bsucc` on Bin.
--
toBin-suc≡bsucc-toBin : {n : ℕ} → toBin (suc n) ≡ bsucc (toBin n)
toBin-suc≡bsucc-toBin {n} = toBin-suc≡bsucc-toBin' {n} {suc n} {n} {n≤n (suc n)} {n≤n n}







-- 
-- NonZero for binary numbers
-- 
-- Similar to `NonZero` on natural numbers. This is especially useful in the context of decrementing
-- 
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

simpl-Zero=NonZeroB-or-End : (b : Bin) → (simpl (Zero b) ≡ Zero (simpl b) × NonZeroB b) ⊎ simpl (Zero b) ≡ End
simpl-Zero=NonZeroB-or-End End = inj₂ refl
simpl-Zero=NonZeroB-or-End (One b) = inj₁ (refl , here)
simpl-Zero=NonZeroB-or-End (Zero b) with simpl b in eq
simpl-Zero=NonZeroB-or-End (Zero b) | End = inj₂ refl
simpl-Zero=NonZeroB-or-End (Zero b) | One b' with simpl-helper-2 b b' eq
simpl-Zero=NonZeroB-or-End (Zero b) | One b' | b'' , P rewrite P = inj₁ (refl , there here)
simpl-Zero=NonZeroB-or-End (Zero b) | Zero b' with simpl-Zero=NonZeroB-or-End b
simpl-Zero=NonZeroB-or-End (Zero b) | Zero b' | inj₁ x = inj₁ (refl , there (x .proj₂))
simpl-Zero=NonZeroB-or-End (Zero b) | Zero b' | inj₂ y rewrite eq = ⊥-elim (absurd y)
  where
    absurd : Zero (Zero b') ≡ End → ⊥
    absurd ()

NonZeroB-bsucc : (b : Bin) → NonZeroB (bsucc b)
NonZeroB-bsucc End = here
NonZeroB-bsucc (One b) = there (NonZeroB-bsucc b)
NonZeroB-bsucc (Zero b) = here

NonZeroB→bdecr-Zero≡One-bdecr : (b' : Bin) → NonZeroB b' → bdecr (Zero b') ≡ One (bdecr b')
NonZeroB→bdecr-Zero≡One-bdecr End ()
NonZeroB→bdecr-Zero≡One-bdecr (One b') here = refl
NonZeroB→bdecr-Zero≡One-bdecr (Zero b') (there nz) rewrite NonZeroB→bdecr-Zero≡One-bdecr b' nz = refl

bdecr-bsucc : {b : Bin} → simpl (bdecr (bsucc b)) ≡ simpl b
bdecr-bsucc {End} = refl
bdecr-bsucc {One b} =
  begin
    simpl (bdecr (bsucc (One b)))
  ≡⟨⟩
    simpl (bdecr (Zero (bsucc b)))
  ≡⟨ cong simpl (NonZeroB→bdecr-Zero≡One-bdecr (bsucc b) (NonZeroB-bsucc b)) ⟩
    One (simpl (bdecr (bsucc b)))
  ≡⟨ cong One (bdecr-bsucc {b}) ⟩
    simpl (One b)
  ∎
  where
    open Relation.Binary.PropositionalEquality.≡-Reasoning

    -- helper : (b' : Bin) → NonZeroB b' → bdecr (Zero b') ≡ One (bdecr b')
    -- helper End ()
    -- helper (One b') here = refl
    -- helper (Zero b') (there nz) rewrite helper b' nz = refl
bdecr-bsucc {Zero b} = refl

-- Performing integer division on any nat greater than 2 returns a number greater than 0.
NonZero/2 : (n : ℕ) → NonZero (2+ n / 2)
NonZero/2 n rewrite divₕ-extractAcc 1 1 n 1 = record { nonZero = Data.Unit.tt }





--------------------------------------
--------------------------------------
toBinFuel-preserved : {n m : ℕ} → n ≤ m → (div-helper 0 1 n 0) ≤ m
toBinFuel-preserved {n} {m} x = s≤s⁻¹ (≤-trans (m/n<m (suc n) 2 (s≤s (s≤s z≤n))) (s≤s x))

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
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
toBin-pred₀ (suc n) (Zero b) ⦃ nz ⦄ H =
  begin
    toBin (pred (suc n))
  ≡⟨ toBin=simpl {pred (suc n)} ⟩
    simpl (toBin (pred (suc n)))
  ≡⟨ sym (bdecr-bsucc {toBin n}) ⟩
    simpl (bdecr (bsucc (toBin n)))
  ≡⟨ cong simpl (cong bdecr (sym (toBin-suc≡bsucc-toBin {n}))) ⟩
    simpl (bdecr (toBin (suc n)))
  ≡⟨ cong simpl (cong bdecr H) ⟩
    simpl (bdecr (Zero (Zero b)))
  ≡⟨ cong simpl (helper (Zero b) (helper' b (subst (λ z → NonZeroB z) H (toBin=simpl'-helper {suc n} {suc n} (n≤n (suc n)) nz)))) ⟩
    simpl (One (bdecr (Zero b)))
  ≡⟨⟩
    One (simpl (bdecr (Zero b)))
  ≡⟨⟩
    simpl (One (bdecr (Zero b)))
  ∎
  where
    open Relation.Binary.PropositionalEquality.≡-Reasoning

    helper : (b' : Bin) → NonZeroB b' → bdecr (Zero b') ≡ One (bdecr b')
    helper End ()
    helper (One b') here = refl
    helper (Zero b') (there nz) rewrite helper b' nz = refl

    helper' : (b' : Bin) → NonZeroB (Zero (Zero b')) → NonZeroB (Zero b')
    helper' End (there (there nz)) = there nz
    helper' (One b') (there nz) = nz
    helper' (Zero b') (there nz) = nz










-- 
-- Function graph for bsucc
--
--
data BSucc : Bin → Bin → Set where
  bsucc-end : BSucc End (One End)
  bsucc-zero : {b : Bin} → BSucc (Zero b) (One b)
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



-- 
-- THEOREM 1: Worst-case complexity of bsucc is 1 + the input length
-- 
-- 
bsucc-cost-max : {b b' : Bin} → (g : BSucc b b') → bsucc-cost g ≤ suc (binLength b)
bsucc-cost-max bsucc-end = s≤s z≤n
bsucc-cost-max bsucc-zero = s≤s z≤n
bsucc-cost-max (bsucc-one g) = s≤s (bsucc-cost-max g)

-- 
-- THEOREM 2: Amortized complexity of bsucc is 2
-- 
-- 
bsucc-amortized-cost-bound : {b b' : Bin} → (g : BSucc b b') → bsucc-amortized-cost g ≡ 2
bsucc-amortized-cost-bound bsucc-end = refl
bsucc-amortized-cost-bound {Zero b} {One b} bsucc-zero =
  begin
    bsucc-amortized-cost (bsucc-zero {b})
  ≡⟨⟩
    bsucc-cost (bsucc-zero {b}) + bsucc-credit (One b) ∸ bsucc-credit (Zero b)
  ≡⟨⟩
    2+ (bsucc-credit b) ∸ bsucc-credit b
  ≡⟨ +-∸-assoc 2 {bsucc-credit b} {bsucc-credit b} (n≤n (bsucc-credit b)) ⟩
    2+ (bsucc-credit b ∸ bsucc-credit b)
  ≡⟨ cong 2+ (n∸n≡0 (bsucc-credit b)) ⟩
    2
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
bsucc-amortized-cost-bound (bsucc-one g) = bsucc-amortized-cost-bound g


-- 
-- Function graph for bdecr
-- 
-- 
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


-- 
-- LEMMA 3: Amortized complexity of bdecr ≤ 2
-- 
-- Note: In the `End`-case, the amortized complexity is actually one (hence ≤ instead of ≡).
-- This is because `bdecr End = End`
-- 
bdecr-amortized-cost-bound : {b b' : Bin} → (g : BDecr b b') → bdecr-amortized-cost g ≤ 2
bdecr-amortized-cost-bound bdecr-end = s≤s z≤n
bdecr-amortized-cost-bound (bdecr-zero g) = bdecr-amortized-cost-bound g
bdecr-amortized-cost-bound {One b} {Zero b} bdecr-one =
  begin
    bdecr-amortized-cost (bdecr-one {b})
  ≡⟨⟩
    bdecr-cost (bdecr-one {b}) + bdecr-credit (Zero b) ∸ bdecr-credit (One b)
  ≡⟨⟩
    2+ (bdecr-credit b) ∸ bdecr-credit b
  ≡⟨ +-∸-assoc 2 (n≤n (bdecr-credit b)) ⟩
    2+ (bdecr-credit b ∸ bdecr-credit b)
  ≡⟨ cong 2+ (n∸n≡0 (bdecr-credit b)) ⟩
    2
  ∎
  where open Data.Nat.Properties.≤-Reasoning


























-- 
-- LEMMA: The binary equivalent of an even number always has a 0 as
--        least-significant bit (i.e. it is even).
-- 
n+2+n+0=even : (n : ℕ) → (n + 2+ (n + zero)) % 2 ≡ 0
n+2+n+0=even n =
  begin
    (n + 2+ (n + zero)) % 2
  ≡⟨ cong (_% 2) (+-suc n (suc (n + 0))) ⟩
    2 * suc n % 2
  ≡⟨ cong (_% 2) (*-comm 2 (suc n)) ⟩
    ((suc n) * 2) % 2
  ≡⟨ m*n%n≡0 n 2 ⟩
    0
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning



toBin-*2' : {n m : ℕ} → m ≥ 2 * n → ⦃ _ : NonZero n ⦄ → toBin' (2 * n) m ≡ Zero (toBin' n m)
toBin-*2' {suc n} {zero} ()
toBin-*2' {suc zero} {suc zero} (s≤s ())
toBin-*2' {suc zero} {2+ m} (s≤s (s≤s H)) = refl
toBin-*2' {2+ n} {suc zero} (s≤s ())
toBin-*2' {2+ n} {2+ m} (s≤s (s≤s H)) rewrite (n+2+n+0=even n) = cong Zero (subst (λ z → toBin' z (suc m) ≡ (toBin' (2+ n) (2+ m))) (sym ([n+2+n+2]/2=2+n n)) (toBin≡toBin' {2+ n} {suc m} {2+ m} (P₁ {n} {m} H) (≤-trans (P₁ {n} {m} H) (s≤s (n≤1+n m)))))
  where
    P₁ : {n' m' : ℕ} → n' + 2+ (n' + 0) ≤ m' → suc m' ≥ 2+ n'
    P₁ {zero} {suc m'} P = s≤s (s≤s z≤n)
    P₁ {suc n'} {suc m'} (s≤s P) = s≤s (P₁ {n'} {m'} (≤-trans (subst (n' + 2+ (n' + 0) ≤_) (sym (+-suc n' (2+ (n' + 0)))) (n≤1+n (n' + 2+ (n' + 0)))) P))

    [n+2+n+2]/2=2+n : (k : ℕ) → 2+ (k + 2+ (k + 0)) / 2 ≡ 2+ k
    [n+2+n+2]/2=2+n k =
      begin
        2+ (k + 2+ (k + 0)) / 2
      ≡⟨⟩
        (2 * (2+ k)) / 2
      ≡⟨ subst (λ z → z / 2 ≡ ((2+ k) * 2) / 2) (sym (*-comm 2 (2+ k))) refl ⟩
        ((2+ k) * 2) / 2
      ≡⟨ m*n/n≡m (2+ k) 2 ⟩
        2+ k
      ∎
      where open Relation.Binary.PropositionalEquality.≡-Reasoning


toBin-*2 : {n : ℕ} → ⦃ _ : NonZero n ⦄ → toBin (2 * n) ≡ Zero (toBin n)
toBin-*2 {suc zero} = refl
toBin-*2 {2+ n} with toBin-*2' {2+ n} {2+ (n + 2+ (n + 0))} (n≤n (2+ (n + 2+ (n + 0))))
... | P rewrite P = cong Zero (toBin≡toBin' {2+ n} {2+ (n + 2+ (n + 0))} {2+ n} (s≤s (s≤s (n≤n+m (2+ (n + 0)) n))) (n≤n (2+ n)))


-- 
-- 2^ n is never zero
-- 
-- 
nonZeroPow2 : {n : ℕ} → NonZero (2^ n)
nonZeroPow2 {n} with 2^n≡suc-m {n}
... | n' , P = subst NonZero (sym P) (record { nonZero = Data.Unit.tt })



-- 
-- The binary representation of 2^n (for any n ∈ ℕ) is a string of n zero-bits,
-- followed by a single one-bit.
-- 
-- 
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


-- 
-- The binary representations of 2^n - 1 is a string of n 1-bits.
-- This (intuitively) follows directly from toBin-pow2≡zeros-one.
-- 
-- 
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
    -- toBin-pred-pow2≡ones-helper (suc m) = cong One (toBin-pred-pow2≡ones-helper m)
    toBin-pred-pow2≡ones-helper (suc m) =
      begin
        simpl (bdecr (zeros (suc m) ++ One End))
      ≡⟨ cong simpl (helper (suc m)) ⟩
        simpl (ones (suc m) ++ Zero End)
      ≡⟨ cong One (simpl-helper m) ⟩
        ones (suc m)
      ∎
      where
        simpl-helper : (n'' : ℕ) → simpl (ones n'' ++ Zero End) ≡ ones n''
        simpl-helper zero = refl
        simpl-helper (suc n'') = cong One (simpl-helper n'')
      
        helper : (n' : ℕ) → bdecr (zeros n' ++ One End) ≡ ones n' ++ Zero End
        helper zero = refl
        helper (suc n') =
          begin
            bdecr (zeros (suc n') ++ One End)
          ≡⟨ NonZeroB→bdecr-Zero≡One-bdecr (zeros n' ++ One End) (nonZeroB-helper n') ⟩
            One (bdecr (zeros n' ++ One End))
          ≡⟨ cong One (helper n') ⟩
            (ones (suc n') ++ Zero End)
          ∎
          where
            open Relation.Binary.PropositionalEquality.≡-Reasoning
            
            -- helper-helper : (b' : Bin) → NonZeroB b' → bdecr (Zero b') ≡ One (bdecr b')
            -- helper-helper End ()
            -- helper-helper (One b') here = refl
            -- helper-helper (Zero b') (there nz) rewrite helper-helper b' nz = refl

            nonZeroB-helper : (m' : ℕ) → NonZeroB (zeros m' ++ One End)
            nonZeroB-helper zero = here
            nonZeroB-helper (suc m') = there (nonZeroB-helper m')

-- 
-- Congruence relation of `++` and `One`
-- 
-- Applying `One` before or after a sequence of ones does not affect
-- the resulting Bin.
-- 
++-congr : (n : ℕ) → (b : Bin) → One (ones n ++ b) ≡ ones n ++ One b
++-congr zero b = refl
++-congr (suc n) b = cong One (++-congr n b)




-- 
-- Conditional simplify
-- 
-- Note first that `simpl (b ++ b')` is not equivalent to `simpl b ++ simpl b'`.
-- In fact, this only holds if `simpl b' ≡ End`.
-- The function `simplMaybe` can be used to account for this, it only
-- simplifies the (first) input if the second input simplifies to `End`.
-- 
-- As a result, `simpl (b ++ b') ≡ simplMaybe b b' ++ simpl b'`
-- 
simplMaybe : (b b' : Bin) → Bin
simplMaybe b b' with simpl b'
... | End = simpl b
... | _ = b

simpl-++-NonZeroB : (b b' : Bin) → ⦃ nz : NonZeroB b' ⦄ → simpl (b ++ b') ≡ b ++ simpl b'
simpl-++-NonZeroB End b' ⦃ nz ⦄ = refl
simpl-++-NonZeroB (One b) b' ⦃ nz ⦄ = cong One (simpl-++-NonZeroB b b')
simpl-++-NonZeroB (Zero b) b' ⦃ nz ⦄ with simpl-Zero=NonZeroB-or-End (b ++ b')
... | inj₁ (eq , nz) rewrite eq = cong Zero (simpl-++-NonZeroB b b')
... | inj₂ eq = ⊥-elim (absurd (Zero b) b' eq)
  where
    absurd : (g g' : Bin) → ⦃ nz' : NonZeroB g' ⦄ → simpl (g ++ g') ≡ End → ⊥
    absurd End (Zero g') ⦃ there nz' ⦄ H = absurd End g' ⦃ nz' ⦄ (simpl-zero=End g' H)
    absurd (Zero g) End ⦃ () ⦄ H
    absurd (Zero g) g' ⦃ nz' ⦄ H = absurd g g' ⦃ nz' ⦄ (simpl-zero=End (g ++ g') H)


-- 
-- LEMMA: Counting zeros in a sequence of ones returns 0.
-- 
-- So we can remove the sequence of ones.
-- 
countZeros[ones++b]=countZeros[b] : (n : ℕ) → (b : Bin) → countZeros (ones n ++ b) ≡ countZeros b
countZeros[ones++b]=countZeros[b] zero End = refl
countZeros[ones++b]=countZeros[b] zero (One b) = refl
countZeros[ones++b]=countZeros[b] zero (Zero b) = refl
countZeros[ones++b]=countZeros[b] (suc n) End = countZeros[ones++b]=countZeros[b] n End
countZeros[ones++b]=countZeros[b] (suc n) (One b) =
  begin
    countZeros (ones (suc n) ++ One b)
  ≡⟨⟩
    countZeros (ones n ++ One b)
  ≡⟨ cong countZeros (sym (++-congr n b)) ⟩
    countZeros (One (ones n ++ b))
  ≡⟨ countZeros[ones++b]=countZeros[b] n b ⟩
    countZeros (One b)
  ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
countZeros[ones++b]=countZeros[b] (suc n) (Zero b) = countZeros[ones++b]=countZeros[b] n (Zero b)

-- 
-- LEMMA: Removing trailing zeros from a sequence of ones
--        does nothing, so we can remove them
-- 
simpl[ones++b]=simpl[b] : (n : ℕ) → (b : Bin) → simpl (ones n ++ b) ≡ ones n ++ simpl b
simpl[ones++b]=simpl[b] zero b = refl
simpl[ones++b]=simpl[b] (suc n) b = cong One (simpl[ones++b]=simpl[b] n b)



-- 
-- LEMMA: Counting zeros over the simplification of two
--        concatenated Bins is equivalent to counting zeros
--        over the (possible) simplification of the first
--        and the (definite) simplification of the second Bin.
-- 
-- See `simplMaybe` for more details.
-- 
distrib-countZeros-simplMaybe : (b b' : Bin) → countZeros (simpl (b ++ b')) ≡ countZeros (simplMaybe b b') + countZeros (simpl b')
distrib-countZeros-simplMaybe b End rewrite ++-End b = +-comm 0 (countZeros (simpl b))
-- distrib-countZeros-simplMaybe b (One b') rewrite simpl-maybe-One b b' rewrite simpl-++-NonZeroB b (One b') ⦃ here ⦄ = countZeros-++ b (One (simpl b'))
distrib-countZeros-simplMaybe b (One b') rewrite simpl-++-NonZeroB b (One b') ⦃ here ⦄ = countZeros-++ b (One (simpl b'))
distrib-countZeros-simplMaybe b (Zero b') with simpl-Zero=NonZeroB-or-End b'
... | inj₁ (eq , nz) rewrite eq rewrite simpl-++-NonZeroB b (Zero b') ⦃ there nz ⦄ rewrite NonZeroB⇒simpl-Zero-comm b' (there nz) = countZeros-++ b (Zero (simpl b'))
... | inj₂ eq rewrite eq rewrite simpl-++ b (Zero b') eq = +-comm 0 (countZeros (simpl b))

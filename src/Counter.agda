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

data BC : Set where
  end : BC
  zero-zero : BC → BC
  zero-one : BC → BC
  one-zero : BC → BC

len-BC : BC → ℕ
len-BC end = 0
len-BC (zero-zero bc) = suc (len-BC bc)
len-BC (zero-one bc) = suc (len-BC bc)
len-BC (one-zero bc) = suc (len-BC bc)

getBins : BC → Bin × Bin
getBins end = End , End
getBins (zero-zero bc') with getBins bc'
... | b , b' = Zero b , Zero b'
getBins (zero-one bc') with getBins bc'
... | b , b' = Zero b , One b'
getBins (one-zero bc') with getBins bc'
... | b , b' = One b , Zero b'

getBins-helper : (bc : BC) → getBins bc ≡ (End , End) ⊎ (∃ λ b → ∃ λ b' → getBins bc ≡ (Zero b , Zero b')) ⊎ (∃ λ b → ∃ λ b' → getBins bc ≡ (Zero b , One b')) ⊎ (∃ λ b → ∃ λ b' → getBins bc ≡ (One b , Zero b'))
getBins-helper end = inj₁ refl
getBins-helper (zero-zero bc) = inj₂ (inj₁ (getBins bc .proj₁ , getBins bc .proj₂ , refl))
getBins-helper (zero-one bc) = inj₂ (inj₂ (inj₁ (getBins bc .proj₁ , getBins bc .proj₂ , refl)))
getBins-helper (one-zero bc) = inj₂ (inj₂ (inj₂ (getBins bc .proj₁ , getBins bc .proj₂ , refl)))

BC-to-Bin : BC → Bin
BC-to-Bin bc with getBins bc
... | b , b' = sub b b'

BC-to-ℕ : BC → ℕ
BC-to-ℕ bc = fromBin (BC-to-Bin bc)

Bin-to-BC : Bin → BC
Bin-to-BC End = end
Bin-to-BC (One b) = one-zero (Bin-to-BC b)
Bin-to-BC (Zero b) = zero-zero (Bin-to-BC b)

ℕ-to-BC : ℕ → BC
ℕ-to-BC n = Bin-to-BC (toBin n)

-- data EQ-BC : BC → BC → Set where
--   reflBC : {bc bc' : BC} → BC-to-ℕ bc ≡ BC-to-ℕ bc' → EQ-BC bc bc'

increment : BC → BC
increment end = one-zero end
increment (zero-zero bc) = one-zero bc
increment (zero-one bc) = zero-zero bc
increment (one-zero bc) = zero-zero (increment bc)

increment-correct : (b : Bin) → increment (Bin-to-BC b) ≡ Bin-to-BC (bsucc b)
increment-correct End = refl
increment-correct (One b) = cong zero-zero (increment-correct b)
increment-correct (Zero b) = cong one-zero refl

-- bdecr-bsucc : {b : Bin} → simpl (bdecr (bsucc b)) ≡ simpl b

lemma-6' : (m n n' : ℕ) → n ≤ n' → m + n ≤ m + n'
lemma-6' zero zero zero z≤n = z≤n
lemma-6' zero zero (suc n') z≤n = z≤n
lemma-6' zero (suc n) zero ()
lemma-6' zero (suc n) (suc n') (s≤s H) = lemma-6' 1 n n' H
lemma-6' (suc m) zero zero z≤n = s≤s (lemma-6' m zero zero z≤n)
lemma-6' (suc m) zero (suc n') z≤n = s≤s (lemma-6' m zero (suc n') z≤n)
lemma-6' (suc m) (suc n) zero ()
lemma-6' (suc m) (suc n) (suc n') (s≤s H) = s≤s (lemma-6' m (suc n) (suc n') (lemma-6' 1 n n' H))

lemma-6 : (m n n' : ℕ) → n < n' → m + n < m + n'
lemma-6 zero zero zero ()
lemma-6 zero zero (suc n') (s≤s H) = s≤s H
lemma-6 zero (suc n) zero ()
lemma-6 zero (suc n) (suc n') (s≤s H) = lemma-6 1 n n' H
lemma-6 (suc m) zero zero ()
lemma-6 (suc m) zero (suc n') (s≤s H) = s≤s (lemma-6 m zero (suc n') (s≤s H))
lemma-6 (suc m) (suc n) zero ()
lemma-6 (suc m) (suc n) (suc n') (s≤s H) = s≤s (lemma-6 m (suc n) (suc n') (lemma-6 1 n n' H))

lemma-7 : (m n n' : ℕ) → m + n < m + n' → n < n'
lemma-7 zero zero zero ()
lemma-7 zero zero (suc n') (s≤s H) = s≤s H
lemma-7 zero (suc n) zero ()
lemma-7 zero (suc n) (suc n') (s≤s H) = s≤s H
lemma-7 (suc m) zero zero (s≤s H) = lemma-7 m 0 zero H
lemma-7 (suc m) zero (suc n') (s≤s H) = s≤s z≤n
lemma-7 (suc m) (suc n) zero (s≤s H) = lemma-7 m (suc n) zero H
lemma-7 (suc m) (suc n) (suc n') (s≤s H) = lemma-7 m (suc n) (suc n') H

-- fromBin->' : {n : ℕ} → (b b' : Bin) → fromBin' n b > fromBin' n b' → 2^ n + fromBin' (suc n) b > fromBin' (suc n) b'
-- fromBin->' {n} (One b) End H with 2^n≡suc-m {n}
-- ... | _ , P rewrite P = s≤s z≤n
-- fromBin->' {n} (One b) (One b') H = {!   !}
-- fromBin->' {n} (One b) (Zero b') H = {!   !}
-- fromBin->' {n} (Zero b) End H = {!   !}
-- fromBin->' {n} (Zero b) (One b') H = {!   !}
-- fromBin->' {n} (Zero b) (Zero b') H = {!   !}

lemma-8 : {n : ℕ} → (b : Bin) → fromBin' n b ≤ fromBin' (suc n) b
lemma-8 {n} End = z≤n
lemma-8 {n} (One b) with 2^n≡suc-m {n}
... | n' , P rewrite P = s<s (≤-trans (lemma-6' n' (fromBin' (suc n) b) (fromBin' (2+ n) b) (lemma-8 {suc n} b)) (subst (n' + fromBin' (2+ n) b ≤_) (sym (+-assoc n' (suc (n' + 0)) (fromBin' (2+ n) b))) (lemma-6' n' (fromBin' (2+ n) b) (suc (n' + 0 + fromBin' (2+ n) b))
   (subst (fromBin' (2+ n) b ≤_) (sym (+-comm (suc n' + 0) (fromBin' (2+ n) b))) (n≤n+m (suc n' + 0) (fromBin' (2+ n) b))))))
lemma-8 {n} (Zero b) = lemma-8 {suc n} b

lemma-8' : {n : ℕ} → (b : Bin) → ⦃ nz : NonZeroB b ⦄ → fromBin' n b < fromBin' (suc n) b
lemma-8' {n} End ⦃ () ⦄
lemma-8' {n} (One b) ⦃ here ⦄ with 2^n≡suc-m {n}
... | n' , P = subst ((2^ n) + fromBin' (suc n) b <_) (sym (+-assoc (2^ n) ((2^ n) + zero) (fromBin' (2+ n) b))) (lemma-6 (2^ n) (fromBin' (suc n) b) ((2^ n) + zero + fromBin' (2+ n) b) (subst (λ z → fromBin' (suc n) b < z + zero + fromBin' (2+ n) b) (sym P) (s<s (≤-trans (lemma-8 {suc n} b) (n≤m+n (n' + zero) (fromBin' (2+ n) b))))))
lemma-8' {n} (Zero b) ⦃ there nz ⦄ = lemma-8' {suc n} b ⦃ nz ⦄

-- lemma-8' : {n : ℕ} → (b : Bin) → fromBin' n (One b) < fromBin' (suc n) (One b)
-- lemma-8' {n} End with 2^n≡suc-m {n}
-- ... | n' , P rewrite P = s<s (subst (suc n' + 0 ≤_) (sym (+-comm (n' + suc (n' + 0)) 0)) (subst (suc n' + 0 ≤_) (sym (+-comm n' (suc n' + 0))) (s<s (n≤n+m n' (n' + 0)))))
-- lemma-8' {n} (One b) = subst ((2^ n) + ((2^ n) + ((2^ n) + zero) + fromBin' (2+ n) b) <_) (sym (+-assoc (2^ n) ((2^ n) + zero) (fromBin' (2+ n) (One b)))) (lemma-6 (2^ n) ((2^ n) + ((2^ n) + zero) + fromBin' (2+ n) b) ((2^ n) + zero + ((2^ n) + ((2^ n) + zero) + ((2^ n) + ((2^ n) + zero) + zero) + fromBin' (2+ (suc n)) b))
--   (<-trans (lemma-8' {suc n} b) (subst
--      (λ z →
--         (2^ n) + z + ((2^ n) + z + zero) + fromBin' (2+ (suc n)) b <
--         z + ((2^ n) + z + ((2^ n) + z + zero) + fromBin' (2+ (suc n)) b))
--      (sym (n+0≡n (2^ n))) (n<m+n (2^ n) ((2^ n) + (2^ n) + ((2^ n) + (2^ n) + zero) +
--         fromBin' (2+ (suc n)) b) (0<2^n n)))))
-- -- lemma-8' {n} (Zero b) = {! lemma-6 (2^ n) (fromBin' (2+ n) b) (((2^ n) + zero) + fromBin' (2+ (suc n)) b) ?  !}
-- lemma-8' {n} (Zero b) =
--   -- subst ((2^ n) + fromBin' (2+ n) b <_) (sym (+-assoc (2^ n) ((2^ n) + zero) (fromBin' (2+ n) (Zero b))))
--   --   (lemma-6 (2^ n) (fromBin' (2+ n) b) ((2^ n) + zero + fromBin' (2+ n) (Zero b))
--   --     {! lemma-8' {suc n} b  !})
--   <-trans (n<m+n ((2^ n) + zero) ((2^ n) + fromBin' (2+ n) b) (subst (0 <_) (sym (+-comm (2^ n) zero)) (0<2^n n)))
--     -- (subst (λ z → z + ((2^ n) + fromBin' (2+ n) b) < (2^ n) + z + fromBin' (2+ (suc n)) b) (sym (n+0≡n (2^ n))) {!   !})
--     (subst (_< (2^ n) + ((2^ n) + zero) + fromBin' (2+ (suc n)) b) (+-assoc ((2^ n) + zero) (2^ n) (fromBin' (2+ n) b))
--       (subst (λ z → z + fromBin' (2+ n) b < (2^ n) + ((2^ n) + zero) + fromBin' (2+ (suc n)) b) (sym (+-comm ((2^ n) + zero) (2^ n)))
--         {!   !}))
-- -- (2^ n) + ((2^ n) + zero) + fromBin' (2+ n) b < (2^ n) + ((2^ n) + zero) + ((2^ n) + ((2^ n) + zero) + zero) + fromBin' (2+ (suc n)) b

-- fromBin->' : {m n : ℕ} → (b b' : Bin) → 2^ m + fromBin' n b > fromBin' n b' → 2^ (suc m) + fromBin' (suc n) b > fromBin' (suc n) b'
-- fromBin->' {m} {n} End End H with 2^n≡suc-m {m}
-- ... | m' , P rewrite P = s≤s z≤n
-- -- 2^ (suc m) > fromBin' (suc n) (One b')
-- fromBin->' {m} {n} End (One b') H = {!   !}
-- fromBin->' {m} {n} End (Zero b') H = {!   !}
-- fromBin->' {m} {n} (One b) End H = {!   !}
-- fromBin->' {m} {n} (One b) (One b') H = {!   !}
-- fromBin->' {m} {n} (One b) (Zero b') H = {!   !}
-- fromBin->' {m} {n} (Zero b) End H = {!   !}
-- fromBin->' {m} {n} (Zero b) (One b') H = {!   !}
-- fromBin->' {m} {n} (Zero b) (Zero b') H = {!   !}

shiftl : {n : ℕ} → (b : Bin) → fromBin' (suc n) b ≡ fromBin' n (Zero b)
shiftl End = refl
shiftl (One b) = refl
shiftl (Zero b) = shiftl b

-- shiftl' : {n : ℕ} → (b : Bin) → fromBin' (suc n) b ≡ 2 * fromBin' n b
-- shiftl' {n} End = refl
-- shiftl' {n} (One b) =
--   begin
--     fromBin' (suc n) (One b)
--   ≡⟨⟩
--     (2^ n) + ((2^ n) + zero) + fromBin' (2+ n) b
--   ≡⟨ subst (λ z → (2^ n) + ((2^ n) + zero) + z ≡ (2^ n) + ((2^ n) + zero) + fromBin' (suc n) b + (fromBin' (suc n) b + zero)) (sym (shiftl' {suc n} b)) (sym (+-assoc (2^ n + ((2^ n) + zero)) (fromBin' (suc n) b) (fromBin' (suc n) b + zero))) ⟩
--     (2^ n) + ((2^ n) + zero) + fromBin' (suc n) b + (fromBin' (suc n) b + zero)
--   ≡⟨ {! go (2^ n) (2^ n) (fromBin' (suc n) b) (fromBin' (suc n) b + zero)  !} ⟩
--   -- (2^ n) + ((2^ n) + zero) + fromBin' (suc n) b + (fromBin' (suc n) b + zero) ≡
--   -- (2^ n) + fromBin' (suc n) b + ((2^ n) + fromBin' (suc n) b + zero)
--     (2^ n) + fromBin' (suc n) b + ((2^ n) + fromBin' (suc n) b + zero)
--   ≡⟨⟩
--     2 * fromBin' n (One b)
--   ∎
--   where
--     go : (m n : ℕ) → 2 * m + 2 * n ≡ m + n + (m + n + zero)
--     go zero zero = refl
--     go zero (suc n) = refl
--     go (suc m) zero rewrite n+0≡n m rewrite +-comm (m + suc m) 0 rewrite +-comm (suc m) 0 = refl
--     go (suc m) (suc n) rewrite n+0≡n m rewrite n+0≡n n rewrite n+0≡n (m + suc n) =
--       begin
--         suc (m + suc m + suc (n + suc n))
--       ≡⟨ cong suc (+-suc (m + suc m) (n + suc n)) ⟩
--         2+ (m + suc m + (n + suc n))
--       ≡⟨⟩
--         2+ ((m + suc m) + (n + suc n))
--       ≡⟨ {! subst (λ z → 2+ z + (n + suc n) ≡ 2+ (suc (m + m) + (n + suc n))) refl ?  !} ⟩
--         2+ (suc (m + m) + (n + suc n))
--       ≡⟨ {!   !} ⟩
--         {!   !}
--       ∎
-- shiftl' {n} (Zero b) = shiftl' b

-- fromBin->' : {n : ℕ} → (b b' : Bin) → (2^ n) + fromBin' n b > fromBin' n b' → (2^ (suc n)) + fromBin' (suc n) b > fromBin' (suc n) b'
-- fromBin->' {n} End End H with 2^n≡suc-m {n}
-- ... | n' , P rewrite P = s≤s z≤n
-- fromBin->' {n} End (One b') H = {!   !}
-- fromBin->' {n} End (Zero b') H = {!   !}
-- fromBin->' {n} (One b) End H = {!   !}
-- fromBin->' {n} (One b) (One b') H = {!   !}
-- fromBin->' {n} (One b) (Zero b') H = {!   !}
-- fromBin->' {n} (Zero b) End H = {!   !}
-- fromBin->' {n} (Zero b) (One b') H = {!   !}
-- -- fromBin->' {n} (Zero b) (Zero b') H = <-trans (fromBin->' {suc n} b b' (<-trans H (subst ((2^ n) + fromBin' (suc n) b <_) (sym (+-assoc (2^ n) ((2^ n) + zero) (fromBin' (suc n) b))) (lemma-6 (2^ n) (fromBin' (suc n) b) ((2^ n) + zero + fromBin' (suc n) b) (subst (λ z → fromBin' (suc n) b < z + fromBin' (suc n) b) (sym (+-comm (2^ n) zero)) {! H  !}))))) {!   !}
-- fromBin->' {n} (Zero b) (Zero b') H = <-trans (fromBin->' {suc n} b b' (<-trans H (subst ((2^ n) + fromBin' (suc n) b <_) (sym (+-assoc (2^ n) ((2^ n) + zero) (fromBin' (suc n) b))) ((lemma-6 (2^ n) (fromBin' (suc n) b) ((2^ n) + zero + fromBin' (suc n) b) (subst (λ z → fromBin' (suc n) b < z + fromBin' (suc n) b) (sym (+-comm (2^ n) zero)) (n<m+n (2^ n) (fromBin' (suc n) b) (0<2^n n))))))))
--   {!   !}

-- fromBin-> : {n : ℕ} → (b b' : Bin) → fromBin' n b > fromBin' n b' → fromBin' (suc n) b > fromBin' (suc n) b'
-- fromBin-> {n} (One b) End H with 2^n≡suc-m {n}
-- ... | n' , P rewrite P = s≤s z≤n
-- fromBin-> {n} (One b) (One b') H = lemma-6 ((2^ n) + ((2^ n) + zero)) (fromBin' (2+ n) b') (fromBin' (2+ n) b) (fromBin-> {suc n} b b' (lemma-7 (2^ n) (fromBin' (suc n) b') (fromBin' (suc n) b) H))
-- fromBin-> {n} (One b) (Zero b') H = {!   !}
-- fromBin-> {n} (Zero b) End H = ≤-trans H (lemma-8 {suc n} b)
-- fromBin-> {n} (Zero b) (One b') H = {!   !}
-- fromBin-> {n} (Zero b) (Zero b') H = fromBin-> {suc n} b b' H

-- >-fromBin : {n : ℕ} → (b b' : Bin) → fromBin' (suc n) b > fromBin' (suc n) b' → fromBin' n b > fromBin' n b'
-- >-fromBin {n} (One b) End H with 2^n≡suc-m {n}
-- ... | n' , P rewrite P = s≤s z≤n
-- >-fromBin {n} (One b) (One b') H = lemma-6 (2^ n) (fromBin' (suc n) b') (fromBin' (suc n) b) (>-fromBin {suc n} b b' (lemma-7 ((2^ n) + ((2^ n) + zero)) (fromBin' (2+ n) b') (fromBin' (2+ n) b) H))
-- >-fromBin {n} (One b) (Zero b') H = {!   !}
-- >-fromBin {n} (Zero b) End H = >-fromBin {suc n} b End H
-- >-fromBin {n} (Zero b) (One b') H = <-trans (lemma-6 (2^ n) (fromBin' (suc n) b') n {!   !}) {!   !}
-- >-fromBin {n} (Zero b) (Zero b') H = >-fromBin {suc n} b b' H

-- >-One : {n : ℕ} → (b b' : Bin) → fromBin' n (One b) > fromBin' n (One b') → fromBin' n b > fromBin' n b'
-- >-One {n} b b' H = {!   !}

fromBinZero' : {n : ℕ} → (b : Bin) → fromBin' n (Zero b) ≡ 0 ⊎ fromBin' n b > 0
fromBinZero' {n} End = inj₁ refl
fromBinZero' {n} (One b) with 2^n≡suc-m {n}
... | n' , P rewrite P = inj₂ (s≤s z≤n)
fromBinZero' {n} (Zero b) = fromBinZero' b

>-End' : {n : ℕ} → (b : Bin) → fromBin' n (Zero b) > 0 → fromBin' n b > 0
>-End' {n} (One b) H with fromBinZero' {suc n} b
>-End' {n} (One b) H | inj₁ x with 2^n≡suc-m {n}
>-End' {n} (One b) H | inj₁ x | n' , P rewrite P = s≤s z≤n
>-End' {n} (One b) H | inj₂ y with 2^n≡suc-m {n}
>-End' {n} (One b) H | inj₂ y | n' , P rewrite P = s≤s z≤n
>-End' {n} (Zero b) H with fromBinZero' {suc n} b
... | inj₁ x rewrite x = ⊥-elim (absurd H)
  where
    absurd : 1 ≤ 0 → ⊥
    absurd ()
... | inj₂ y = y

>-End : (b : Bin) → fromBin (Zero b) > 0 → fromBin b > 0
>-End b H = >-End' {0} b H

-- >-Zero' : {n : ℕ} → (b b' : Bin) → fromBin' n (Zero b) > fromBin' n (Zero b') → fromBin' n b > fromBin' n b'
-- >-Zero' {n} (One b) End H with 2^n≡suc-m {n}
-- ... | n' , P rewrite P = s≤s z≤n
-- >-Zero' {n} (One b) (One b') H = lemma-6 (2^ n) (fromBin' (suc n) b') (fromBin' (suc n) b) {!   !}
-- >-Zero' {n} (One b) (Zero b') H = {!   !}
-- >-Zero' {n} (Zero b) End H = >-End' {suc n} b H
-- >-Zero' {n} (Zero b) (One b') H = {!   !}
-- >-Zero' {n} (Zero b) (Zero b') H = >-Zero' {suc n} b b' H

-- bsucc-sub-bdecr : (b b' : Bin) → fromBin b > fromBin b' → bsucc (sub (bdecr b) b') ≡ sub b b'
-- bsucc-sub-bdecr (One b) End H = refl
-- bsucc-sub-bdecr (One b) (One b') H = cong Zero (bsucc-sub-bdecr b b' (>-One {0} b b' H))
-- bsucc-sub-bdecr (One b) (Zero b') H = refl
-- -- bsucc-sub-bdecr (Zero b) End H = cong Zero (bsucc-sub-bdecr b End {!   !})
-- bsucc-sub-bdecr (Zero b) End H = cong Zero (bsucc-sub-bdecr b End (>-End b H))
-- bsucc-sub-bdecr (Zero b) (One b') H = refl
-- bsucc-sub-bdecr (Zero b) (Zero b') H = cong Zero (bsucc-sub-bdecr b b' {!   !})

-- lemma-2 : (bc : BC) → BC-to-Bin (increment bc) ≡ bsucc (BC-to-Bin bc)
-- lemma-2 end = refl
-- lemma-2 (zero-zero bc) = refl
-- lemma-2 (zero-one bc) =
--   begin
--     BC-to-Bin (increment (zero-one bc))
--   ≡⟨⟩
--     BC-to-Bin (zero-zero bc)
--   ≡⟨⟩
--     Zero (BC-to-Bin bc)
--   ≡⟨ {!   !} ⟩
--     bsucc (BC-to-Bin (zero-one bc))
--   ∎
-- lemma-2 (one-zero bc) =
--   begin
--     BC-to-Bin (increment (one-zero bc))
--   ≡⟨⟩
--     BC-to-Bin (zero-zero (increment bc))
--   ≡⟨⟩
--     Zero (BC-to-Bin (increment bc))
--   ≡⟨ cong Zero (lemma-2 bc) ⟩
--     Zero (bsucc (BC-to-Bin bc))
--   ≡⟨⟩
--     bsucc (BC-to-Bin (one-zero bc))
--   ∎
-- lemma-2 : (bc : BC) → (p : PositiveBC bc) → BC-to-Bin (increment bc) ≡ bsucc (BC-to-Bin bc)
-- lemma-2 end ()
-- lemma-2 (zero-zero bc) (there p) = refl
-- lemma-2 (zero-one bc) ()
-- lemma-2 (one-zero bc) here =
--   begin
--     BC-to-Bin (increment (one-zero bc))
--   ≡⟨⟩
--     BC-to-Bin (zero-zero (increment bc))
--   ≡⟨⟩
--     Zero (BC-to-Bin (increment bc))
--   -- ≡⟨ cong Zero (lemma-2 bc {!   !}) ⟩
--   ≡⟨ {!   !} ⟩
--     Zero (bsucc (BC-to-Bin bc))
--   ≡⟨⟩
--     bsucc (BC-to-Bin (one-zero bc))
--   ∎

-- increment-correct' : (bc : BC) → (p : PositiveBC bc) → BC-to-ℕ (increment bc) ≡ suc (BC-to-ℕ bc)
-- increment-correct' end ()
-- increment-correct' (zero-zero bc) (there p) = refl
-- increment-correct' (zero-one bc) ()
-- increment-correct' (one-zero bc) here =
--   begin
--     BC-to-ℕ (increment (one-zero bc))
--   ≡⟨⟩
--     BC-to-ℕ (zero-zero (increment bc))
--   ≡⟨⟩
--     fromBin (Zero (BC-to-Bin (increment bc)))
--   ≡⟨ {!   !} ⟩
--     fromBin (Zero (bsucc (BC-to-Bin bc)))
--   ≡⟨⟩
--     fromBin (bsucc (One (BC-to-Bin bc)))
--   ≡⟨ fromBin-bsucc≡-suc-fromBin {One (BC-to-Bin bc)} ⟩
--     suc (fromBin (One (BC-to-Bin bc)))
--   ≡⟨⟩
--     suc (fromBin (BC-to-Bin (one-zero bc)))
--   ≡⟨⟩
--     suc (BC-to-ℕ (one-zero bc))
--   ∎

-- fromBin-bsucc≡-suc-fromBin : {b : Bin} → fromBin (bsucc b) ≡ suc (fromBin b)

decrement : BC → BC
decrement end = end
decrement (zero-zero bc) = zero-one bc
decrement (zero-one bc) = zero-zero (decrement bc)
decrement (one-zero bc) = zero-zero bc

sub-zeros : {n : ℕ} {b : Bin} → n ≤ blength b → sub b (zeros n) ≡ b
sub-zeros {zero} {End} z≤n = refl
sub-zeros {zero} {One b} z≤n = cong One (sub-zeros z≤n)
sub-zeros {zero} {Zero b} z≤n = cong Zero (sub-zeros z≤n)
sub-zeros {suc n} {End} ()
sub-zeros {suc n} {One b} (s≤s H) = cong One (sub-zeros H)
sub-zeros {suc n} {Zero b} (s≤s H) = cong Zero (sub-zeros H)

lemma-3 : {b1 b2 : Bin} {bc : BC} → getBins bc ≡ (b1 , b2) → blength b1 ≡ blength b2
lemma-3 {End} {End} {end} H = refl
lemma-3 {One b1} {Zero b2} {one-zero bc} refl = cong suc (lemma-3 {b1} {b2} {bc} refl)
lemma-3 {Zero b1} {One b2} {zero-one bc} refl = cong suc (lemma-3 {b1} {b2} {bc} refl)
lemma-3 {Zero b1} {Zero b2} {zero-zero bc} refl = cong suc (lemma-3 {b1} {b2} {bc} refl)

max : ℕ → ℕ → ℕ
max m zero = m
max zero (suc n) = suc n
max (suc m) (suc n) = suc (max m n)

max-comm : (m n : ℕ) → max m n ≡ max n m
max-comm zero zero = refl
max-comm (suc m) zero = refl
max-comm zero (suc n) = refl
max-comm (suc m) (suc n) = cong suc (max-comm m n)

lemma-4 : (bc : BC) → BC-to-Bin (one-zero bc) ≡ One (BC-to-Bin bc)
lemma-4 end = refl
lemma-4 (zero-zero bc) = refl
lemma-4 (zero-one bc) = refl
lemma-4 (one-zero bc) = refl

lemma-5 : (bc : BC) → BC-to-Bin (zero-zero bc) ≡ Zero (BC-to-Bin bc)
lemma-5 end = refl
lemma-5 (zero-zero bc) = refl
lemma-5 (zero-one bc) = refl
lemma-5 (one-zero bc) = refl

blength-sub : {b1 b2 : Bin} → blength (sub b1 b2) ≡ max (blength b1) (blength b2)
blength-sub {End} {End} = refl
blength-sub {End} {One b2} rewrite max-comm (blength b2) 0 = cong suc (blength-sub {End} {b2})
blength-sub {End} {Zero b2} rewrite max-comm (blength b2) 0 = cong suc (blength-sub {End} {b2})
blength-sub {One b1} {End} = cong suc (blength-sub {b1} {End})
blength-sub {One b1} {One b2} = cong suc (blength-sub {b1} {b2})
blength-sub {One b1} {Zero b2} = cong suc (blength-sub {b1} {b2})
blength-sub {Zero b1} {End} = cong suc (blength-sub {b1} {End})
blength-sub {Zero b1} {One b2} rewrite len-bdecr b1 = cong suc (blength-sub {bdecr b1} {b2})
blength-sub {Zero b1} {Zero b2} = cong suc (blength-sub {b1} {b2})

lemma-1 : {b : Bin} → one-zero (Bin-to-BC b) ≡ Bin-to-BC (One b)
lemma-1 = refl

BC-from-to : (b : Bin) → BC-to-Bin (Bin-to-BC b) ≡ b
BC-from-to End = refl
BC-from-to (One b) =
  begin
    BC-to-Bin (Bin-to-BC (One b))
  ≡⟨⟩
    BC-to-Bin (one-zero (Bin-to-BC b))
  ≡⟨⟩
    One (BC-to-Bin (Bin-to-BC b))
  ≡⟨ cong One (BC-from-to b) ⟩
    One b
  ∎
BC-from-to (Zero b) =
  begin
    BC-to-Bin (Bin-to-BC (Zero b))
  ≡⟨⟩
    BC-to-Bin (zero-zero (Bin-to-BC b))
  ≡⟨⟩
    Zero (BC-to-Bin (Bin-to-BC b))
  ≡⟨ cong Zero (BC-from-to b) ⟩
    Zero b
  ∎

BC-correct : (b : Bin) → (BC-to-Bin (increment (Bin-to-BC b))) ≡ bsucc b
BC-correct End = refl
BC-correct (One b) with getBins (Bin-to-BC b) in eq
... | _ =
  begin
    BC-to-Bin (increment (Bin-to-BC (One b)))
  ≡⟨⟩
    BC-to-Bin (increment (one-zero (Bin-to-BC b)))
  ≡⟨⟩
    BC-to-Bin (zero-zero (increment (Bin-to-BC b)))
  ≡⟨⟩
    Zero (BC-to-Bin (increment (Bin-to-BC b)))
  ≡⟨ cong Zero (BC-correct b) ⟩
    Zero (bsucc b)
  ≡⟨⟩
    bsucc (One b)
  ∎
BC-correct (Zero b) =
  begin
    BC-to-Bin (increment (Bin-to-BC (Zero b)))
  ≡⟨⟩
    BC-to-Bin (Bin-to-BC (One b))
  ≡⟨ BC-from-to (One b) ⟩
    One b
  ∎


data BC-Increment : BC → BC → Set where
  inc-end : BC-Increment end (one-zero end)
  inc-zero-zero : {bc : BC} → BC-Increment (zero-zero bc) (one-zero bc)
  inc-zero-one : {bc : BC} → BC-Increment (zero-one bc) (zero-zero bc)
  inc-one-zero : {bc bc' : BC} → BC-Increment bc bc' → BC-Increment (one-zero bc) (zero-zero bc')

cost-BC-Increment : {bc bc' : BC} → BC-Increment bc bc' → ℕ
cost-BC-Increment inc-end = 1
cost-BC-Increment inc-zero-zero = 1
cost-BC-Increment inc-zero-one = 1
cost-BC-Increment (inc-one-zero x) = suc (cost-BC-Increment x)

credit-BC-Increment : BC → ℕ
credit-BC-Increment end = 0
credit-BC-Increment (zero-zero bc) = credit-BC-Increment bc
credit-BC-Increment (zero-one bc) = suc (credit-BC-Increment bc)
credit-BC-Increment (one-zero bc) = suc (credit-BC-Increment bc)

potential-amortized-BC-Increment : {bc bc' : BC} → BC-Increment bc bc' → ℕ
potential-amortized-BC-Increment inc-end = 2
potential-amortized-BC-Increment inc-zero-zero = 2
potential-amortized-BC-Increment inc-zero-one = 0
potential-amortized-BC-Increment (inc-one-zero bcInc) = potential-amortized-BC-Increment bcInc

amortized-cost-BC-Increment : {bc bc' : BC} → BC-Increment bc bc' → ℕ
amortized-cost-BC-Increment {bc} {bc'} bcInc = cost-BC-Increment bcInc + credit-BC-Increment bc' ∸ credit-BC-Increment bc

potential-amortized-BC-Increment-constant : {bc bc' : BC} → (bcInc : BC-Increment bc bc') → potential-amortized-BC-Increment bcInc ≤ 2
potential-amortized-BC-Increment-constant inc-end = s≤s (s≤s z≤n)
potential-amortized-BC-Increment-constant inc-zero-zero = s≤s (s≤s z≤n)
potential-amortized-BC-Increment-constant inc-zero-one = z≤n
potential-amortized-BC-Increment-constant (inc-one-zero bcInc) = potential-amortized-BC-Increment-constant bcInc

amortized-cost-BC-Increment-const : {bc bc' : BC} → (inc : BC-Increment bc bc') → amortized-cost-BC-Increment inc ≤ 2
amortized-cost-BC-Increment-const {end} {one-zero end} inc-end = s≤s (s≤s z≤n)
amortized-cost-BC-Increment-const {zero-zero bc} {one-zero bc} inc-zero-zero rewrite +-∸-assoc 2 {credit-BC-Increment bc} {credit-BC-Increment bc} (n≤n (credit-BC-Increment bc)) rewrite n∸n≡0 (credit-BC-Increment bc) = s≤s (s≤s z≤n)
amortized-cost-BC-Increment-const {zero-one bc} {zero-zero bc} inc-zero-one rewrite n∸n≡0 (credit-BC-Increment bc) = z≤n
amortized-cost-BC-Increment-const {one-zero bc} {zero-zero bc'} (inc-one-zero inc) = amortized-cost-BC-Increment-const inc

-- Verify that the amortized cost is never negative (since we use ∸)
amortized-cost-BC-Increment-sane : {bc bc' : BC} → (inc : BC-Increment bc bc') → credit-BC-Increment bc ≤ cost-BC-Increment inc + credit-BC-Increment bc'
amortized-cost-BC-Increment-sane {end} {one-zero bc'} inc-end = z≤n
amortized-cost-BC-Increment-sane {zero-zero bc} {one-zero bc} inc-zero-zero = n≤m+n 2 (credit-BC-Increment (zero-zero bc))
amortized-cost-BC-Increment-sane {zero-one bc} {zero-zero bc} inc-zero-one = n≤n (credit-BC-Increment (zero-one bc))
amortized-cost-BC-Increment-sane {one-zero bc} {zero-zero bc'} (inc-one-zero inc) = s≤s (amortized-cost-BC-Increment-sane inc)

-- 
-- 
-- 
-- 
-- 
-- 
-- 
-- 
-- 

data BC-Decrement : BC → BC → Set where
  decr-end : BC-Decrement end end
  decr-zero-zero : {bc : BC} → BC-Decrement (zero-zero bc) (zero-one bc)
  decr-zero-one : {bc bc' : BC} → BC-Decrement bc bc' → BC-Decrement (zero-one bc) (zero-zero bc')
  decr-one-zero : {bc : BC} → BC-Decrement (one-zero bc) (zero-zero bc)

correct-BC-Decrement : {bc bc' : BC} → (bcDecr : BC-Decrement bc bc') → decrement bc ≡ bc'
correct-BC-Decrement decr-end = refl
correct-BC-Decrement decr-zero-zero = refl
correct-BC-Decrement (decr-zero-one bcDecr) = cong zero-zero (correct-BC-Decrement bcDecr)
correct-BC-Decrement decr-one-zero = refl

data BC-Op : BC → BC → Set where
  bc-decr : {bc bc' : BC} → BC-Decrement bc bc' → BC-Op bc bc'
  bc-incr : {bc bc' : BC} → BC-Increment bc bc' → BC-Op bc bc'

potential-BC-Op : (bc : BC) → ℕ
potential-BC-Op end = 0
potential-BC-Op (zero-zero bc) = potential-BC-Op bc
potential-BC-Op (zero-one bc) = suc (potential-BC-Op bc)
potential-BC-Op (one-zero bc) = suc (potential-BC-Op bc)

cost-BC-Op : {bc bc' : BC} → BC-Op bc bc' → ℕ
cost-BC-Op (bc-decr decr-end) = 0
cost-BC-Op (bc-incr inc-end) = 1
cost-BC-Op (bc-decr decr-zero-zero) = 1
cost-BC-Op (bc-incr inc-zero-zero) = 1
cost-BC-Op (bc-decr (decr-zero-one x)) = suc (cost-BC-Op (bc-decr x))
cost-BC-Op (bc-incr inc-zero-one) = 1
cost-BC-Op (bc-decr decr-one-zero) = 1
cost-BC-Op (bc-incr (inc-one-zero x)) = suc (cost-BC-Op (bc-incr x))

correct-potential-BC-Op : (bc : BC) → potential-BC-Op end ≤ potential-BC-Op bc
correct-potential-BC-Op end = z≤n
correct-potential-BC-Op (zero-zero bc) = correct-potential-BC-Op bc
correct-potential-BC-Op (zero-one bc) = z≤n
correct-potential-BC-Op (one-zero bc) = z≤n

amortized-cost-BC-Op : {bc bc' : BC} → BC-Op bc bc' → ℕ
amortized-cost-BC-Op {bc} {bc'} bcOp = cost-BC-Op bcOp + potential-BC-Op bc' ∸ potential-BC-Op bc

lemma-9 : (n : ℕ) → 2+ n ∸ n ≡ 2
lemma-9 zero = refl
lemma-9 (suc n) = lemma-9 n

lemma-9' : (m n : ℕ) → m + n ∸ n ≡ m
lemma-9' zero zero = refl
lemma-9' (suc m) zero = cong suc (+-comm m 0)
lemma-9' m (suc n) =
  begin
    m + suc n ∸ suc n
  ≡⟨ subst (λ z → z ∸ suc n ≡ suc m + n ∸ suc n) (sym (+-suc m n)) refl ⟩
    suc m + n ∸ suc n
  ≡⟨ lemma-9' m n ⟩
    m
  ∎

lemma-10 : (m n k : ℕ) → suc m + n ∸ suc k ≡ m + n ∸ k
lemma-10 m n k = refl

lemma-11 : (n : ℕ) → 1 + n ∸ suc n ≡ 0
lemma-11 zero = refl
lemma-11 (suc n) = lemma-11 n

lemma-12 : (n : ℕ) → 1 + suc n ∸ n ≡ 2
lemma-12 zero = refl
lemma-12 (suc n) = lemma-12 n

constant-amortized-cost-BC-Op : {bc bc' : BC} → (bcOp : BC-Op bc bc') → amortized-cost-BC-Op bcOp ≤ 2
constant-amortized-cost-BC-Op {end} {end} (bc-decr decr-end) = z≤n
constant-amortized-cost-BC-Op {zero-zero bc} {zero-one bc} (bc-decr decr-zero-zero) rewrite lemma-9 (potential-BC-Op bc) = s≤s (s≤s z≤n)
constant-amortized-cost-BC-Op {zero-one bc} {zero-zero bc'} (bc-decr (decr-zero-one x)) = constant-amortized-cost-BC-Op {bc} {bc'} (bc-decr x)
constant-amortized-cost-BC-Op {one-zero bc} {zero-zero bc} (bc-decr decr-one-zero) rewrite lemma-11 (potential-BC-Op bc) = z≤n
constant-amortized-cost-BC-Op {end} {one-zero bc} (bc-incr inc-end) = s≤s (s≤s z≤n)
constant-amortized-cost-BC-Op {zero-zero bc} {one-zero bc} (bc-incr inc-zero-zero) rewrite lemma-12 (potential-BC-Op bc) = s≤s (s≤s z≤n)
constant-amortized-cost-BC-Op {zero-one bc} {zero-zero bc} (bc-incr inc-zero-one) rewrite lemma-11 (potential-BC-Op bc) = z≤n
constant-amortized-cost-BC-Op {one-zero bc} {zero-zero bc'} (bc-incr (inc-one-zero x)) rewrite lemma-10 (cost-BC-Op (bc-incr x)) (potential-BC-Op bc) (potential-BC-Op bc') = constant-amortized-cost-BC-Op (bc-incr x)



















































--------------------------------------
-- Decrementing ----------------------
--------------------------------------



















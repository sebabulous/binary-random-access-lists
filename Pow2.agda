open import Data.Nat
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; subst ; sym)
open import Data.Nat.Properties
open import Data.Product
  using (∃ ; _,_)
open import Data.Nat.DivMod
  using ([m+kn]%n≡m%n)

open Relation.Binary.PropositionalEquality.≡-Reasoning

n+0≡n : (n : ℕ) → n + 0 ≡ n
n+0≡n zero = refl
n+0≡n (suc n) = cong suc (n+0≡n n)

≡⇒≤ : {m n : ℕ} → m ≡ n → m ≤ n
≡⇒≤ {zero} refl = z≤n
≡⇒≤ {suc m} refl = s≤s (≡⇒≤ refl)

n≤n : (n : ℕ) → n ≤ n
n≤n zero = z≤n
n≤n (suc n) = s≤s (n≤n n)

n≤n+m : (m n : ℕ) → n ≤ n + m
n≤n+m _ zero = z≤n
n≤n+m m (suc n) = s≤s (n≤n+m m n)

n≤m+n : (m n : ℕ) → n ≤ m + n
n≤m+n zero zero = z≤n
n≤m+n zero (suc n) = s≤s (n≤m+n zero n)
n≤m+n (suc m) zero = z≤n
n≤m+n (suc m) (suc n) = s<s (subst (n ≤_) (sym (+-suc m n)) (n≤m+n (suc m) n))



--
2^_ : ℕ → ℕ
2^ 0 = 1
2^ (suc n) = 2 * (2^ n)

2^[m+n]≡2^m*2^n : (m n : ℕ) → 2^ (m + n) ≡ 2^ m * 2^ n
2^[m+n]≡2^m*2^n zero n = sym (+-identityʳ (2^ n))
2^[m+n]≡2^m*2^n (suc m) n =
  begin
    2 * 2^ (m + n)
  ≡⟨ cong (2 *_) (2^[m+n]≡2^m*2^n m n) ⟩
    2 * (2^ m * 2^ n)
  ≡⟨ sym (*-assoc 2 (2^ m) (2^ n)) ⟩
    (2 * 2^ m) * 2^ n
  ∎

2^n≡suc-m : {n : ℕ} → ∃ λ m → 2^ n ≡ suc m
2^n≡suc-m {zero} = 0 , refl
2^n≡suc-m {suc n} with 2^n≡suc-m {n}
... | n' , snd = suc (n' + n') , subst (λ z → z + (z + 0) ≡ suc (suc (n' + n'))) (sym snd) (cong suc (begin
    n' + (suc n' + 0)
  ≡⟨ subst (λ z → n' + z ≡ n' + suc n') (sym (n+0≡n (suc n'))) refl ⟩
    n' + suc n'
  ≡⟨ +-suc n' n' ⟩
    suc (n' + n')
  ∎))



















--
-- Some unused lemmas
--

0<pow2 : {n : ℕ} → 0 < 2^ n
0<pow2 {zero} = s≤s z≤n
0<pow2 {suc n} with 0<pow2 {n}
... | w = ≤-trans w (n≤n+m ((2^ n) + 0) (2^ n))

pow2%2≡0 : {n : ℕ} → 2^ (suc n) % 2 ≡ 0
pow2%2≡0 {n} =
  begin
    2^ (suc n) % 2
  ≡⟨⟩
    (2 * 2^ n) % 2
  ≡⟨ subst (λ z → z % 2 ≡ (2^ n * 2) % 2) (*-comm (2^ n) 2) refl ⟩
    (2^ n * 2) % 2
  ≡⟨⟩
    (0 + 2^ n * 2) % 2
  ≡⟨ [m+kn]%n≡m%n 0 (2^ n) 2 ⟩
    0 % 2
  ≡⟨⟩
    0
  ∎
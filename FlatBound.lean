import Mathlib

namespace FlatBound
open Finset ArithmeticFunction

def w (p : ℕ) : ℚ :=
  if p = 2 then 2 else if p = 3 then 5/2 else if p = 5 then 39/8 else
  if p = 7 then 51/8 else if p = 13 then 51/4 else (p : ℚ) - 1

def G (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

lemma gm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : G (a*b) = G a * G b := by
  unfold G
  rw [((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map w).prod_eq,
    List.map_append, List.prod_append]

lemma gp {p : ℕ} (hp : p.Prime) : G p = w p := by
  simp [G, Nat.primeFactorsList_prime hp]

lemma wb {p : ℕ} (hp : p.Prime) : 2 ≤ w p ∧ w p ≤ p ∧ (p : ℚ) - 1 ≤ w p := by
  have h : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : p ≠ 2 → (3:ℚ) ≤ p := by
    intro he
    exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  unfold w
  split_ifs <;> first | subst p; norm_num | (have := h3 (by assumption); refine ⟨?_,?_,?_⟩ <;> linarith)

lemma gb {n : ℕ} (h : 0 < n) : 1 ≤ G n ∧ G n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · subst n; simp [G]
    obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd he
    subst n
    have hm : 0 < m := Nat.pos_of_mul_pos_left h
    have lt : m < p*m := by nlinarith [hp.two_le]
    obtain ⟨lo,hi⟩ := ih m lt hm
    rw [gm hp.pos hm, gp hp, Nat.cast_mul]
    exact ⟨one_le_mul_of_one_le_of_one_le (by linarith [(wb hp).1]) lo,
      mul_le_mul (wb hp).2.1 hi (by linarith) (by positivity)⟩

lemma gpos {n : ℕ} (h : 0 < n) : 0 < G n := by linarith [(gb h).1]

lemma big {n : ℕ} (h : 5 ≤ n) : 39/8 ≤ G n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    subst n
    have hm : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < p*m)
    rw [gm hp.pos hm, gp hp]
    by_cases he : 5 ≤ m
    · have lt : m < p*m := by nlinarith [hp.two_le]
      nlinarith [ih m lt he, (wb hp).1]
    by_cases hh : 6 ≤ p
    · have : (6:ℚ) ≤ p := by exact_mod_cast hh
      nlinarith [(wb hp).2.2,(gb hm).1]
    have := hp.two_le
    interval_cases p <;> interval_cases m <;> first | omega | decide +kernel

def cost (p : ℕ) : ℚ :=
  if p = 3 then 8/5 else if p = 5 then 40/39 else if p = 7 then 64/51 else
  if p = 19 then 13/12 else if p = 31 then 16/15 else if p = 127 then 64/63 else 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma small : ∀ p : Fin 103, p.val.Prime → p.val ≠ 2 →
    G (p.val+1) ≤ w p.val * cost p.val := by decide +kernel

lemma cost_ge (p : ℕ) : 1 ≤ cost p := by unfold cost; split_ifs <;> norm_num

lemma ordinary {p q : ℕ} (hp : 103 ≤ p) (hq : q.Prime) (ho : q ≠ 2)
    (hd : q ∣ p+1) (he : 2*q ≤ p+1) : G (p+1) ≤ w p := by
  obtain ⟨m,hm⟩ := hd
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < q*m)
  have hm2 : 2 ≤ m := by nlinarith [hq.pos]
  have H : w q * (m : ℚ) ≤ (p : ℚ) - 1 := by
    have hi : (p : ℚ)+1 = q*(m:ℚ) := by exact_mod_cast hm
    have hl : (103:ℚ) ≤ p := by exact_mod_cast hp
    have ht : (2:ℚ) ≤ m := by exact_mod_cast hm2
    unfold w
    split_ifs <;> first | contradiction | (subst q; norm_num at hi; linarith) | nlinarith
  rw [hm, gm hq.pos hm0, gp hq]
  refine le_trans (mul_le_mul_of_nonneg_left (gb hm0).2 (by linarith [(wb hq).1])) ?_
  unfold w at *
  simpa [show p ≠ 2 by omega,show p ≠ 3 by omega,show p ≠ 5 by omega,
    show p ≠ 7 by omega,show p ≠ 13 by omega] using H

def budget (j : ℕ) : ℚ := (2:ℚ)^j / (2^j - 4)

lemma bpow {j : ℕ} (h : 11 ≤ j) : (2048:ℚ) ≤ 2^j := by
  convert (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h) using 1
  norm_num

lemma bge {j : ℕ} (h : 11 ≤ j) : 1 ≤ budget j := by
  have := bpow h
  unfold budget
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma bmono {i j : ℕ} (hi : 11 ≤ i) (hij : i ≤ j) : budget j ≤ budget i := by
  have hh := bpow hi
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hij
  unfold budget
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

def Extra (p j : ℕ) : Prop := 11 ≤ j ∧ p+1 = 2^j

lemma local_bound {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    G (p+1) ≤ G p * cost p ∨
    ∃ j, Extra p j ∧ G (p+1) * budget (j+1) ≤ G p * cost p * budget j := by
  rw [gp hp]
  by_cases hs : p < 103
  · exact Or.inl (small ⟨p,hs⟩ hp hne)
  have odd := hp.eq_two_or_odd.resolve_left hne
  obtain ⟨j,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1 ≠ 0)
  by_cases hm : m = 1
  · rw [hm,mul_one] at he
    by_cases hj : 11 ≤ j
    · right
      refine ⟨j,⟨hj,he⟩,?_⟩
      have h1 := bpow hj
      have h2 : (p:ℚ)+1 = 2^j := by exact_mod_cast he
      have h3 := bge (show 11 ≤ j+1 by omega)
      have h4 := bge hj
      have h5 := (gb (by omega : 0 < p+1)).2
      push_cast at h5
      refine le_trans (mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ budget (j+1))) ?_
      have hw : (p:ℚ) - 1 ≤ w p * cost p := by nlinarith [(wb hp).1,(wb hp).2.2,cost_ge p]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by linarith : 0 ≤ budget j))
      unfold budget
      rw [pow_succ, ← h2]
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · left
      interval_cases j <;> norm_num at he <;> try omega
      all_goals subst p
      all_goals first | decide +kernel | exact False.elim ((by decide +kernel : ¬ Nat.Prime _) hp)
  · left
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hm
    have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨u,hu⟩ := ho; omega
    have hj : j ≠ 0 := by rintro rfl; simp at he; obtain ⟨u,hu⟩ := ho; omega
    have hqle := Nat.le_of_dvd (by obtain ⟨u,hu⟩ := ho; omega : 0 < m) hd
    have ht : 2 ≤ 2^j := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ j by omega)
    have hl := ordinary (show 103 ≤ p by omega) hq hq2 (he.symm ▸ (dvd_mul_of_dvd_right hd (2^j))) (by rw [he]; exact Nat.mul_le_mul ht hqle)
    exact hl.trans (le_mul_of_one_le_right (by linarith [(wb hp).1]) (cost_ge p))


lemma combined (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2)
    (i : ℕ) (hi : 11 ≤ i) (hx : ∀ p ∈ s, ∀ j, Extra p j → i ≤ j) :
    (∏ p ∈ s, G (p+1)) ≤ (∏ p ∈ s, (G p * cost p)) * budget i := by
  induction s using Finset.induction_on_min generalizing i with
  | empty => simpa using bge hi
  | insert p s lt ih =>
    have hn : p ∉ s := fun h => lt_irrefl p (lt p h)
    have hp := hs p (mem_insert_self ..)
    have hr : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2 := fun q h => hs q (mem_insert_of_mem h)
    rw [prod_insert hn, prod_insert hn]
    have hv : 0 ≤ G (p+1) := (gpos (by omega : 0 < p+1)).le
    have hu : 0 ≤ G p * cost p := mul_nonneg (gpos hp.1.pos).le (by linarith [cost_ge p])
    have ht : 0 ≤ ∏ q ∈ s, (G q * cost q) := Finset.prod_nonneg (fun q h =>
      mul_nonneg (gpos (hr q h).1.pos).le (by linarith [cost_ge q]))
    rcases local_bound hp.1 hp.2 with h|⟨j,hj,h⟩
    · have t := ih hr i hi (fun q hq => hx q (mem_insert_of_mem hq))
      rw [mul_assoc (G p * cost p)]
      exact (mul_le_mul_of_nonneg_left t hv).trans (mul_le_mul_of_nonneg_right h
        (mul_nonneg ht (by linarith [bge hi])))
    · have hji := hx p (mem_insert_self ..) j hj
      have ha : ∀ q ∈ s, ∀ k, Extra q k → j+1 ≤ k := by
         intro q hq k hk
         by_contra! l
         have he := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show k ≤ j by omega)
         have hl := lt q hq
         have ht1 := hj.2
         have ht2 := hk.2
         omega
      have t := ih hr (j+1) (by omega) ha
      have hh := h.trans (mul_le_mul_of_nonneg_left (bmono hi hji) hu)
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left t hv
        _ = (G (p+1)*budget (j+1)) * (∏ q ∈ s, (G q * cost q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh ht
        _ = _ := by ring

lemma total_cost (s : Finset ℕ) : 2 * (∏ p ∈ s, cost p) * budget 11 < 39/8 := by
  let u : Finset ℕ := {3,5,7,19,31,127}
  have ht : (∏ p ∈ s, cost p) ≤ ∏ p ∈ s ∪ u, cost p :=
    prod_le_prod_of_subset_of_one_le₀ subset_union_left (fun p _ => by linarith [cost_ge p])
      (fun p _ _ => cost_ge p)
  have he : (∏ p ∈ u, cost p) = ∏ p ∈ s ∪ u, cost p := by
    apply prod_subset subset_union_right
    intro p _ hn
    simp [u] at hn
    unfold cost
    split_ifs <;> simp_all
  rw [← he] at ht
  have hu : 2 * (∏ p ∈ u, cost p) * budget 11 < 39/8 := by decide +kernel
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
    (by linarith [bge (le_refl 11)])) hu

lemma gmprod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, 0 < f p) :
    G (∏ p ∈ s, f p) = ∏ p ∈ s, G (f p) := by
  induction s using Finset.induction_on with
  | empty => simp [G]
  | @insert p s hn ih =>
    have hr : ∀ q ∈ s, 0 < f q := fun q h => hf q (mem_insert_of_mem h)
    rw [prod_insert hn, prod_insert hn, gm (hf p (mem_insert_self ..)) (prod_pos hr), ih hr]

lemma g2 (a : ℕ) : G (2^a) = 2^a := by
  induction a with
  | zero => simp [G]
  | succ a ih =>
    rw [pow_succ, gm (by positivity) (by decide), ih, pow_succ, gp Nat.prime_two]
    norm_num [w]

lemma sigma_alt (a : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2) :
    sigma 1 (2^a * ∏ p ∈ s, p) = (2^(a+1)-1) * ∏ p ∈ s, (p+1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, mul_one, sigma_one_apply_prime_pow Nat.prime_two]
    have h := geom_sum_mul_add (1:ℕ) (a+1)
    norm_num at h
    omega
  | @insert p s hn ih =>
    have hp := hs p (mem_insert_self ..)
    have hr : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 2 := fun q h => hs q (mem_insert_of_mem h)
    have hc : Nat.Coprime p (2^a * ∏ q ∈ s, q) := by
      refine Nat.Coprime.mul_right (((Nat.coprime_primes hp.1 Nat.prime_two).mpr hp.2).pow_right a)
        (Nat.Coprime.prod_right ?_)
      intro q hq
      exact (Nat.coprime_primes hp.1 (hr q hq).1).mpr (by rintro rfl; contradiction)
    have he : sigma 1 p = p+1 := by
      simpa [sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) hp.1)
    rw [prod_insert hn, prod_insert hn, mul_left_comm (2^a) p,
      isMultiplicative_sigma.map_mul_of_coprime hc, ih hr, he, mul_left_comm]

/-- A sharp upper bound on the multiplicity of a flat multiperfect number. -/
theorem flat_bound (a k : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2)
    (h : sigma 1 (2^a * ∏ p ∈ s, p) = k * (2^a * ∏ p ∈ s, p)) : k ≤ 4 := by
  by_contra! hk
  rw [sigma_alt a s hs] at h
  have hp : ∀ p ∈ s, 0 < p := fun p h => (hs p h).1.pos
  have hq : ∀ p ∈ s, 0 < p+1 := fun p _ => Nat.succ_pos _
  have ha : 0 < 2^(a+1)-1 := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^a := by positivity
    omega
  have hb : G (2^(a+1)-1) ≤ (2:ℚ)^(a+1) := by
    refine (gb ha).2.trans ?_
    exact_mod_cast (Nat.sub_le (2^(a+1)) 1)
  have hc := combined s hs 11 le_rfl (fun _ _ _ hj => hj.1)
  rw [prod_mul_distrib] at hc
  have hw := congrArg G h.symm
  rw [gm (by omega) (mul_pos (by positivity) (prod_pos hp)), gm (by positivity) (prod_pos hp),
    g2, gmprod s (fun p => p) hp, gm ha (prod_pos hq), gmprod s (fun p => p+1) hq] at hw
  have hx : 0 < (2:ℚ)^a * ∏ p ∈ s, G p :=
    mul_pos (by positivity) (prod_pos (fun p h => gpos (hp p h)))
  have hy : 0 ≤ ∏ p ∈ s, G (p+1) :=
    prod_nonneg (fun p h => (gpos (hq p h)).le)
  apply lt_irrefl (G k * ((2:ℚ)^a * ∏ p ∈ s, G p))
  calc
    _ = _ := hw
    _ ≤ _ := mul_le_mul hb hc hy (by positivity)
    _ = 2 * (∏ p ∈ s, cost p) * budget 11 * ((2:ℚ)^a * ∏ p ∈ s, G p) := by ring
    _ < _ := mul_lt_mul_of_pos_right ((total_cost s).trans_le (big hk)) hx

/-- The known example d7 of Broughan and Zhou attains the bound. -/
theorem sharp : ∃ (a : ℕ) (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p ∧ p ≠ 2) ∧
    2^a * (∏ p ∈ s, p) = 1379454720 ∧
    sigma 1 (2^a * ∏ p ∈ s, p) = 4 * (2^a * ∏ p ∈ s, p) := by
  let s : Finset ℕ := {3,5,7,19,37,73}
  have hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 2 := by decide +kernel
  refine ⟨8, s, hs, by decide +kernel, ?_⟩
  rw [sigma_alt 8 s hs]
  decide +kernel

end FlatBound

#print axioms FlatBound.flat_bound
#print axioms FlatBound.sharp

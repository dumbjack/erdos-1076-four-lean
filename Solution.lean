/-
Copyright 2026 Hong Haomiao (洪浩淼). Formalized in Lean 4 by Gemini Neon.
Original problem statement from google-deepmind/formal-conjectures
(FormalConjectures/ErdosProblems/1076.lean, Apache-2.0).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Some `m` vertices span at least `k` edges. -/
def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ k ≤ #{e ∈ H | e ⊆ S}

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding `e` edges on `v` vertices (not necessarily induced). -/
noncomputable def configurationExtremalNumber (n r v e : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsSubgraph v e

end Hypergraph

open Filter Asymptotics

namespace Erdos1076

/--
$\mathrm{ex}_3(n,\mathcal{F}_k)$, where $\mathcal{F}_k$ is the family of all $3$-uniform
hypergraphs with $k$ vertices and $k-2$ edges: the maximum number of edges of a $3$-uniform
hypergraph on $n$ vertices in which no $k$ vertices span at least $k-2$ edges.
-/
noncomputable abbrev ex (n k : ℕ) : ℕ :=
  Hypergraph.configurationExtremalNumber n 3 k (k - 2)

section Proof

/-! ### Part 1: Upper bound via double counting of pairs -/

private lemma disjoint_powersetCard_two_of_not_containsSubgraph {n : ℕ}
    {H : Finset (Finset (Fin n))}
    (hunif : ∀ e ∈ H, e.card = 3)
    (hforb : ¬ H.ContainsSubgraph 4 2) :
    (H : Set (Finset (Fin n))).Pairwise fun e₁ e₂ ↦
      Disjoint (e₁.powersetCard 2) (e₂.powersetCard 2) := by
  intro e₁ he₁ e₂ he₂ hne
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [Finset.mem_powersetCard] at hp₁ hp₂
  have hsub : p ⊆ e₁ ∩ e₂ := Finset.subset_inter hp₁.1 hp₂.1
  have hge : 2 ≤ (e₁ ∩ e₂).card := by
    calc 2 = p.card := hp₁.2.symm
      _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card hsub
  have he₁_card : e₁.card = 3 := hunif e₁ he₁
  have he₂_card : e₂.card = 3 := hunif e₂ he₂
  have hlt : (e₁ ∩ e₂).card < 3 := by
    by_contra h
    have h1 : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hsub12 : e₁ ⊆ e₂ := by
      rw [← h1]
      exact Finset.inter_subset_right
    have heq : e₁ = e₂ :=
      Finset.eq_of_subset_of_card_le hsub12 (by omega)
    exact hne heq
  have hinter : (e₁ ∩ e₂).card = 2 := by omega
  have hunion : (e₁ ∪ e₂).card = 4 := by
    have h := Finset.card_union_add_card_inter e₁ e₂
    omega
  apply hforb
  refine ⟨e₁ ∪ e₂, hunion, ?_⟩
  have hpair : ({e₁, e₂} : Finset (Finset (Fin n))) ⊆ H.filter (· ⊆ e₁ ∪ e₂) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_filter]
    rcases he with rfl | rfl
    · exact ⟨he₁, Finset.subset_union_left⟩
    · exact ⟨he₂, Finset.subset_union_right⟩
  calc 2 = ({e₁, e₂} : Finset (Finset (Fin n))).card := (Finset.card_pair hne).symm
    _ ≤ (H.filter (· ⊆ e₁ ∪ e₂)).card := Finset.card_le_card hpair

open scoped Classical in
private lemma extremalNumber_le {n r m : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    (h : ∀ H, (∀ e ∈ H, e.card = r) → P H → H.card ≤ m) :
    Hypergraph.extremalNumber n r P ≤ m := by
  unfold Hypergraph.extremalNumber
  refine Finset.sup_le fun H hH ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hH
  exact h H (fun e he ↦ (Finset.mem_powersetCard.mp (hH.1 he)).2) hH.2

open scoped Classical in
private lemma le_extremalNumber {n r : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    {H : Finset (Finset (Fin n))} (hunif : ∀ e ∈ H, e.card = r) (hP : P H) :
    H.card ≤ Hypergraph.extremalNumber n r P := by
  unfold Hypergraph.extremalNumber
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun e he ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hunif e he⟩, hP⟩

private lemma six_mul_ex_four_le (n : ℕ) : 6 * ex n 4 ≤ n * (n - 1) := by
  have hsup : ex n 4 ≤ n.choose 2 / 3 := by
    unfold ex Hypergraph.configurationExtremalNumber
    refine extremalNumber_le fun H hunif hforb ↦ ?_
    have hpw := disjoint_powersetCard_two_of_not_containsSubgraph hunif hforb
    have hbi : (H.biUnion fun e ↦ e.powersetCard 2).card = 3 * H.card := by
      rw [Finset.card_biUnion hpw]
      have hconst : ∀ e ∈ H, (e.powersetCard 2).card = 3 := by
        intro e he
        rw [Finset.card_powersetCard, hunif e he]
        rfl
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsub2 : (H.biUnion fun e ↦ e.powersetCard 2) ⊆
        (Finset.univ : Finset (Fin n)).powersetCard 2 := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨e, _, hp⟩
      rw [Finset.mem_powersetCard] at hp ⊢
      exact ⟨Finset.subset_univ _, hp.2⟩
    have hle : 3 * H.card ≤ n.choose 2 := by
      calc 3 * H.card = (H.biUnion fun e ↦ e.powersetCard 2).card := hbi.symm
        _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := Finset.card_le_card hsub2
        _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    omega
  have hch : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  omega

/-! ### Part 2: Lower bound via Bose's (1939) Steiner Triple System construction -/

private def boseInv2 (k : ℕ) : ZMod (2 * k + 1) := ((k + 1 : ℕ) : ZMod (2 * k + 1))

private lemma two_mul_boseInv2 (k : ℕ) :
    (2 : ZMod (2 * k + 1)) * boseInv2 k = 1 := by
  unfold boseInv2
  have hz : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
  have h1 : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      ((2 * (k + 1) : ℕ) : ZMod (2 * k + 1)) := by push_cast; rfl
  rw [h1]
  have h2 : ((2 * (k + 1) : ℕ) : ZMod (2 * k + 1)) =
      ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) + 1 := by
    rw [← Nat.cast_add_one]
    congr 1
  rw [h2, hz, zero_add]

private lemma two_mul_boseInv2_mul (k : ℕ) (x : ZMod (2 * k + 1)) :
    2 * (boseInv2 k * x) = x := by
  calc 2 * (boseInv2 k * x) = (2 * boseInv2 k) * x := by ring
    _ = 1 * x := by rw [two_mul_boseInv2]
    _ = x := one_mul x

private def boseVert (k : ℕ) (x : ZMod (2 * k + 1)) : Finset (ZMod (2 * k + 1) × ZMod 3) :=
  {(x, 0), (x, 1), (x, 2)}

private def boseSlant (k : ℕ) (p : Finset (ZMod (2 * k + 1))) (i : ZMod 3) :
    Finset (ZMod (2 * k + 1) × ZMod 3) :=
  p.image (fun x ↦ (x, i)) ∪ {(boseInv2 k * (∑ x ∈ p, x), i + 1)}

private lemma boseVert_card (k : ℕ) (x : ZMod (2 * k + 1)) : (boseVert k x).card = 3 := by
  unfold boseVert
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

private lemma boseSlant_card (k : ℕ) {p : Finset (ZMod (2 * k + 1))} (hp : p.card = 2)
    (i : ZMod 3) : (boseSlant k p i).card = 3 := by
  unfold boseSlant
  have hdisj : Disjoint (p.image fun x ↦ (x, i)) {(boseInv2 k * ∑ x ∈ p, x, i + 1)} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨x, _, hx⟩
    have hi : i = i + 1 := congrArg Prod.snd hx
    have : (0 : ZMod 3) = 1 := by linear_combination hi
    exact absurd this (by decide)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hinj : Function.Injective (fun x : ZMod (2 * k + 1) ↦ (x, i)) := fun _ _ h ↦
    congrArg Prod.fst h
  rw [Finset.card_image_of_injective p hinj, hp]

private lemma boseVert_filter_snd_card (k : ℕ) (x : ZMod (2 * k + 1)) (j : ZMod 3) :
    ((boseVert k x).filter fun v ↦ v.2 = j).card = 1 := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl | rfl | rfl
  · have h : (boseVert k x).filter (fun v ↦ v.2 = 0) = {(x, 0)} := by
      ext ⟨a, b⟩
      simp [boseVert]
      tauto
    rw [h, Finset.card_singleton]
  · have h : (boseVert k x).filter (fun v ↦ v.2 = 1) = {(x, 1)} := by
      ext ⟨a, b⟩
      simp [boseVert]
      tauto
    rw [h, Finset.card_singleton]
  · have h : (boseVert k x).filter (fun v ↦ v.2 = 2) = {(x, 2)} := by
      ext ⟨a, b⟩
      simp [boseVert]
      tauto
    rw [h, Finset.card_singleton]

private lemma boseSlant_filter_snd_self (k : ℕ) (p : Finset (ZMod (2 * k + 1))) (i : ZMod 3) :
    (boseSlant k p i).filter (fun v ↦ v.2 = i) = p.image (fun x ↦ (x, i)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, boseSlant, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, hx, rfl, rfl⟩ | ⟨rfl, rfl⟩, hb⟩
    · exact ⟨x, hx, rfl, rfl⟩
    · have : (1 : ZMod 3) = 0 := by linear_combination hb
      exact absurd this (by decide)
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨Or.inl ⟨x, hx, rfl, rfl⟩, rfl⟩

private lemma boseSlant_filter_snd_card_ne (k : ℕ) (p : Finset (ZMod (2 * k + 1)))
    (i j : ZMod 3) (hne : j ≠ i) :
    ((boseSlant k p i).filter fun v ↦ v.2 = j).card ≤ 1 := by
  have hsub : (boseSlant k p i).filter (fun v ↦ v.2 = j) ⊆
      {(boseInv2 k * ∑ x ∈ p, x, i + 1)} := by
    intro ⟨a, b⟩ hv
    simp only [Finset.mem_filter, boseSlant, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton, Prod.mk.injEq] at hv ⊢
    rcases hv with ⟨⟨x, _, rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
    · exact absurd rfl hne
    · exact ⟨rfl, rfl⟩
  calc ((boseSlant k p i).filter fun v ↦ v.2 = j).card
      ≤ ({(boseInv2 k * ∑ x ∈ p, x, i + 1)} : Finset _).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton _

private def boseVertSet (k : ℕ) : Finset (Finset (ZMod (2 * k + 1) × ZMod 3)) :=
  (Finset.univ : Finset (ZMod (2 * k + 1))).image (boseVert k)

private def boseSlantSet (k : ℕ) : Finset (Finset (ZMod (2 * k + 1) × ZMod 3)) :=
  (((Finset.univ : Finset (ZMod (2 * k + 1))).powersetCard 2) ×ˢ (Finset.univ : Finset (ZMod 3))).image
    (fun pi ↦ boseSlant k pi.1 pi.2)

private def boseFamily (k : ℕ) : Finset (Finset (ZMod (2 * k + 1) × ZMod 3)) :=
  boseVertSet k ∪ boseSlantSet k

private lemma mem_boseVert_fst {k : ℕ} {x a : ZMod (2 * k + 1)} {b : ZMod 3}
    (h : (a, b) ∈ boseVert k x) : a = x := by
  simp only [boseVert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

private lemma boseFamily_card (k : ℕ) :
    (boseFamily k).card = (2 * k + 1) + 3 * (2 * k + 1).choose 2 := by
  unfold boseFamily
  have hdisj : Disjoint (boseVertSet k) (boseSlantSet k) := by
    rw [Finset.disjoint_left]
    intro e hv hs
    rw [boseVertSet, Finset.mem_image] at hv
    rw [boseSlantSet, Finset.mem_image] at hs
    rcases hv with ⟨x, _, rfl⟩
    rcases hs with ⟨⟨p, i⟩, hpi, heq⟩
    rw [Finset.mem_product, Finset.mem_powersetCard] at hpi
    have h1 := boseVert_filter_snd_card k x i
    rw [← heq, boseSlant_filter_snd_self] at h1
    have hinj : Function.Injective (fun a : ZMod (2 * k + 1) ↦ (a, i)) := fun _ _ h ↦
      congrArg Prod.fst h
    rw [Finset.card_image_of_injective p hinj, hpi.1.2] at h1
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hV : (boseVertSet k).card = 2 * k + 1 := by
    unfold boseVertSet
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, ZMod.card]
    · intro x y hxy
      have hx : (x, (0 : ZMod 3)) ∈ boseVert k x := by simp [boseVert]
      rw [hxy] at hx
      exact mem_boseVert_fst hx
  have hS : (boseSlantSet k).card = 3 * (2 * k + 1).choose 2 := by
    unfold boseSlantSet
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
        ZMod.card, ZMod.card, mul_comm]
    · intro ⟨p₁, i₁⟩ h₁ ⟨p₂, i₂⟩ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at h₁ h₂
      have hi : i₁ = i₂ := by
        by_contra hne
        have hle := boseSlant_filter_snd_card_ne k p₂ i₂ i₁ hne
        rw [← heq, boseSlant_filter_snd_self] at hle
        have hinj : Function.Injective (fun a : ZMod (2 * k + 1) ↦ (a, i₁)) := fun _ _ h ↦
          congrArg Prod.fst h
        rw [Finset.card_image_of_injective p₁ hinj, h₁.1.2] at hle
        omega
      subst hi
      have hp : p₁ = p₂ := by
        have hf : (boseSlant k p₁ i₁).filter (fun v ↦ v.2 = i₁) =
            (boseSlant k p₂ i₁).filter (fun v ↦ v.2 = i₁) := by rw [heq]
        rw [boseSlant_filter_snd_self, boseSlant_filter_snd_self] at hf
        ext x
        have hx : (x, i₁) ∈ p₁.image (fun a ↦ (a, i₁)) ↔ (x, i₁) ∈ p₂.image (fun a ↦ (a, i₁)) := by
          rw [hf]
        simpa using hx
      exact Prod.ext hp rfl
  rw [hV, hS]

private lemma boseFamily_unif (k : ℕ) : ∀ e ∈ boseFamily k, e.card = 3 := by
  intro e he
  rw [boseFamily, Finset.mem_union] at he
  rcases he with hv | hs
  · rw [boseVertSet, Finset.mem_image] at hv
    rcases hv with ⟨x, _, rfl⟩
    exact boseVert_card k x
  · rw [boseSlantSet, Finset.mem_image] at hs
    rcases hs with ⟨⟨p, i⟩, hpi, rfl⟩
    rw [Finset.mem_product, Finset.mem_powersetCard] at hpi
    exact boseSlant_card k hpi.1.2 i

private lemma zmod3_pair_eq (i j : ZMod 3) (h1 : j = i ∨ j = i + 1)
    (h2 : j + 1 = i ∨ j + 1 = i + 1) : i = j := by
  revert i j
  decide

private lemma zmod3_ne_adj (j₁ j₂ : ZMod 3) (hj : j₁ ≠ j₂) : j₂ = j₁ + 1 ∨ j₁ = j₂ + 1 := by
  revert j₁ j₂ hj
  decide

private lemma boseFamily_unique_same_layer (k : ℕ) {e : Finset (ZMod (2 * k + 1) × ZMod 3)}
    (he : e ∈ boseFamily k) {x₁ x₂ : ZMod (2 * k + 1)} {j : ZMod 3}
    (hne : x₁ ≠ x₂) (h₁ : (x₁, j) ∈ e) (h₂ : (x₂, j) ∈ e) :
    e = boseSlant k {x₁, x₂} j := by
  rw [boseFamily, Finset.mem_union] at he
  rcases he with hv | hs
  · rw [boseVertSet, Finset.mem_image] at hv
    rcases hv with ⟨x, _, rfl⟩
    exact absurd ((mem_boseVert_fst h₁).trans (mem_boseVert_fst h₂).symm) hne
  · rw [boseSlantSet, Finset.mem_image] at hs
    rcases hs with ⟨⟨p, i⟩, hpi, rfl⟩
    rw [Finset.mem_product, Finset.mem_powersetCard] at hpi
    have hj : j = i := by
      by_contra hne_ji
      have hle := boseSlant_filter_snd_card_ne k p i j hne_ji
      have hsub : ({(x₁, j), (x₂, j)} : Finset _) ⊆ (boseSlant k p i).filter (fun v ↦ v.2 = j) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [Finset.mem_filter]
        rcases hv with rfl | rfl
        · exact ⟨h₁, rfl⟩
        · exact ⟨h₂, rfl⟩
      have h2le : 2 ≤ ((boseSlant k p i).filter fun v ↦ v.2 = j).card := by
        have hpair : (x₁, j) ≠ (x₂, j) := fun h ↦ hne (congrArg Prod.fst h)
        calc 2 = ({(x₁, j), (x₂, j)} : Finset _).card := (Finset.card_pair hpair).symm
          _ ≤ ((boseSlant k p i).filter fun v ↦ v.2 = j).card := Finset.card_le_card hsub
      omega
    subst hj
    have hx₁ : x₁ ∈ p := by
      have hf : (x₁, j) ∈ (boseSlant k p j).filter (fun v ↦ v.2 = j) :=
        Finset.mem_filter.mpr ⟨h₁, rfl⟩
      rw [boseSlant_filter_snd_self] at hf
      simpa using hf
    have hx₂ : x₂ ∈ p := by
      have hf : (x₂, j) ∈ (boseSlant k p j).filter (fun v ↦ v.2 = j) :=
        Finset.mem_filter.mpr ⟨h₂, rfl⟩
      rw [boseSlant_filter_snd_self] at hf
      simpa using hf
    have hp : p = {x₁, x₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne, hpi.1.2]
    rw [hp]

private lemma boseFamily_unique_adj_layer (k : ℕ) {e : Finset (ZMod (2 * k + 1) × ZMod 3)}
    (he : e ∈ boseFamily k) {x₁ x₂ : ZMod (2 * k + 1)} {j : ZMod 3}
    (h₁ : (x₁, j) ∈ e) (h₂ : (x₂, j + 1) ∈ e) :
    (x₁ = x₂ ∧ e = boseVert k x₁) ∨ (x₁ ≠ x₂ ∧ e = boseSlant k {x₁, 2 * x₂ - x₁} j) := by
  rw [boseFamily, Finset.mem_union] at he
  rcases he with hv | hs
  · rw [boseVertSet, Finset.mem_image] at hv
    rcases hv with ⟨x, _, rfl⟩
    have hx₁ := mem_boseVert_fst h₁
    have hx₂ := mem_boseVert_fst h₂
    left
    exact ⟨hx₁.trans hx₂.symm, by rw [hx₁]⟩
  · rw [boseSlantSet, Finset.mem_image] at hs
    rcases hs with ⟨⟨p, i⟩, hpi, rfl⟩
    rw [Finset.mem_product, Finset.mem_powersetCard] at hpi
    have mem_snd : ∀ {a b}, (a, b) ∈ boseSlant k p i → b = i ∨ b = i + 1 := by
      intro a b hab
      simp only [boseSlant, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
        Prod.mk.injEq] at hab
      rcases hab with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hij : i = j := zmod3_pair_eq i j (mem_snd h₁) (mem_snd h₂)
    subst hij
    have hx₁ : x₁ ∈ p := by
      have hf : (x₁, i) ∈ (boseSlant k p i).filter (fun v ↦ v.2 = i) :=
        Finset.mem_filter.mpr ⟨h₁, rfl⟩
      rw [boseSlant_filter_snd_self] at hf
      simpa using hf
    have hsum : boseInv2 k * (∑ z ∈ p, z) = x₂ := by
      simp only [boseSlant, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
        Prod.mk.injEq] at h₂
      rcases h₂ with ⟨_, _, _, hi⟩ | ⟨hx, _⟩
      · have : (0 : ZMod 3) = 1 := by linear_combination hi
        exact absurd this (by decide)
      · exact hx.symm
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hpi.1.2
    have hsum2 : u + v = 2 * x₂ := by
      have h := congrArg (fun z : ZMod (2 * k + 1) ↦ (2 : ZMod (2 * k + 1)) * z) hsum
      rw [two_mul_boseInv2_mul, Finset.sum_pair huv] at h
      exact h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁
    have hpair_eq : ({u, v} : Finset (ZMod (2 * k + 1))) = {x₁, 2 * x₂ - x₁} ∧ x₁ ≠ x₂ := by
      rcases hx₁ with rfl | rfl
      · have hv_eq : v = 2 * x₂ - x₁ := by linear_combination hsum2
        have hne : x₁ ≠ x₂ := by
          intro heq
          apply huv
          rw [hv_eq, heq]
          ring
        exact ⟨by rw [hv_eq], hne⟩
      · have hu_eq : u = 2 * x₂ - x₁ := by linear_combination hsum2
        have hne : x₁ ≠ x₂ := by
          intro heq
          apply huv
          rw [hu_eq, heq]
          ring
        refine ⟨?_, hne⟩
        rw [hu_eq, Finset.pair_comm]
    right
    exact ⟨hpair_eq.2, by rw [hpair_eq.1]⟩

private lemma boseFamily_linear (k : ℕ) :
    (boseFamily k : Set (Finset (ZMod (2 * k + 1) × ZMod 3))).Pairwise
      fun e₁ e₂ ↦ (e₁ ∩ e₂).card ≤ 1 := by
  intro e₁ he₁ e₂ he₂ hne
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  rw [Finset.mem_inter] at ha hb
  rcases a with ⟨x₁, j₁⟩
  rcases b with ⟨x₂, j₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    have hx : x₁ ≠ x₂ := fun h ↦ hab (Prod.ext h rfl)
    have h1 := boseFamily_unique_same_layer k he₁ hx ha.1 hb.1
    have h2 := boseFamily_unique_same_layer k he₂ hx ha.2 hb.2
    exact hne (h1.trans h2.symm)
  · rcases zmod3_ne_adj j₁ j₂ hj with rfl | rfl
    · have h1 := boseFamily_unique_adj_layer k he₁ ha.1 hb.1
      have h2 := boseFamily_unique_adj_layer k he₂ ha.2 hb.2
      rcases h1 with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases h2 with ⟨hx', h2e⟩ | ⟨hx', h2e⟩
      · exact hne h2e.symm
      · exact hx' hx
      · exact hx hx'
      · exact hne h2e.symm
    · have h1 := boseFamily_unique_adj_layer k he₁ hb.1 ha.1
      have h2 := boseFamily_unique_adj_layer k he₂ hb.2 ha.2
      rcases h1 with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases h2 with ⟨hx', h2e⟩ | ⟨hx', h2e⟩
      · exact hne h2e.symm
      · exact hx' hx
      · exact hx hx'
      · exact hne h2e.symm

private lemma not_containsSubgraph_of_linear_unif {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)}
    (hunif : ∀ e ∈ H, e.card = 3)
    (hlin : (H : Set (Finset V)).Pairwise fun e₁ e₂ ↦ (e₁ ∩ e₂).card ≤ 1) :
    ¬ H.ContainsSubgraph 4 2 := by
  rintro ⟨S, hScard, h2le⟩
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.filter (· ⊆ S)).card)
  rw [Finset.mem_filter] at he₁ he₂
  have hsub : e₁ ∪ e₂ ⊆ S := Finset.union_subset he₁.2 he₂.2
  have hu_le : (e₁ ∪ e₂).card ≤ 4 := by
    calc (e₁ ∪ e₂).card ≤ S.card := Finset.card_le_card hsub
      _ = 4 := hScard
  have hi_le : (e₁ ∩ e₂).card ≤ 1 := hlin he₁.1 he₂.1 hne
  have h := Finset.card_union_add_card_inter e₁ e₂
  rw [hunif e₁ he₁.1, hunif e₂ he₂.1] at h
  omega

open scoped Classical in
private lemma bose_lower_bound {n : ℕ} (hn : 6 ≤ n) :
    (n - 5) * (n - 6) ≤ 6 * ex n 4 := by
  set k := (n - 3) / 6 with hk_def
  set t := 2 * k + 1 with ht_def
  have h3t_le : 3 * t ≤ n := by omega
  have hn_le : n ≤ 3 * t + 5 := by omega
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  let emb : ZMod (2 * k + 1) × ZMod 3 ↪ Fin n :=
    ⟨fun v ↦ ⟨v.1.val + (2 * k + 1) * v.2.val, by
        have h1 : v.1.val < 2 * k + 1 := v.1.val_lt
        have h2 : v.2.val < 3 := v.2.val_lt
        nlinarith⟩,
     by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have hval : a₁.val + (2 * k + 1) * b₁.val = a₂.val + (2 * k + 1) * b₂.val :=
        congrArg Fin.val h
      have ha₁ : a₁.val < 2 * k + 1 := a₁.val_lt
      have ha₂ : a₂.val < 2 * k + 1 := a₂.val_lt
      have hb : b₁.val = b₂.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : b₁.val + 1 ≤ b₂.val := hlt
          nlinarith
        · have : b₂.val + 1 ≤ b₁.val := hgt
          nlinarith
      have ha : a₁.val = a₂.val := by
        rw [hb] at hval; omega
      exact Prod.ext (ZMod.val_injective _ ha) (ZMod.val_injective _ hb)⟩
  let H : Finset (Finset (Fin n)) := (boseFamily k).image (Finset.map emb)
  have hH_card : H.card = (boseFamily k).card := by
    apply Finset.card_image_of_injective
    intro e₁ e₂ h
    exact Finset.map_injective emb h
  have hH_unif : ∀ e ∈ H, e.card = 3 := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨f, hf, rfl⟩
    rw [Finset.card_map]
    exact boseFamily_unif k f hf
  have hH_lin : (H : Set (Finset (Fin n))).Pairwise fun e₁ e₂ ↦ (e₁ ∩ e₂).card ≤ 1 := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨f₁, hf₁, rfl⟩
    rcases he₂ with ⟨f₂, hf₂, rfl⟩
    have hfne : f₁ ≠ f₂ := fun h ↦ hne (by rw [h])
    rw [← Finset.map_inter, Finset.card_map]
    exact boseFamily_linear k hf₁ hf₂ hfne
  have hH_forb : ¬ H.ContainsSubgraph 4 2 :=
    not_containsSubgraph_of_linear_unif hH_unif hH_lin
  have hle_ex : H.card ≤ ex n 4 :=
    le_extremalNumber hH_unif hH_forb
  have h6card : 6 * (boseFamily k).card = (3 * t) * (3 * t - 1) := by
    rw [boseFamily_card k, ← ht_def]
    have hch : t.choose 2 = t * (t - 1) / 2 := Nat.choose_two_right t
    have heven : 2 ∣ t * (t - 1) := by
      have h : t - 1 = 2 * k := by omega
      rw [h]
      exact ⟨t * k, by ring⟩
    rw [hch]
    have h2 : 2 * (t * (t - 1) / 2) = t * (t - 1) := Nat.mul_div_cancel' heven
    have hmul : 6 * (t + 3 * (t * (t - 1) / 2)) = 6 * t + 9 * (2 * (t * (t - 1) / 2)) := by ring
    rw [hmul, h2]
    have ht1 : 1 ≤ t := by omega
    zify [ht1, show 1 ≤ 3 * t by omega]
    ring
  have hmono : (n - 5) * (n - 6) ≤ (3 * t) * (3 * t - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

end Proof

/--
Brown, Erdős, and Sós [BES73] proved that $\mathrm{ex}_3(n,\mathcal{F}_4)\sim \frac{n^2}{6}$.
-/
theorem erdos_1076.variants.four :
    (fun n : ℕ ↦ (ex n 4 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 6 := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ 1 - 11 / (n : ℝ) + 30 / (n : ℝ) ^ 2)
      (h := fun _ : ℕ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have h1 : Tendsto (fun n : ℕ ↦ (11 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ (30 : ℝ) / (n : ℝ) ^ 2) atTop (nhds 0) := by
        have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hsq
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2
    · filter_upwards [eventually_ge_atTop 6] with n hn
      simp only [Pi.div_apply]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlow_nat : (n - 5) * (n - 6) ≤ 6 * ex n 4 := bose_lower_bound hn
      have hlow_real : (((n - 5) * (n - 6) : ℕ) : ℝ) ≤ (6 * ex n 4 : ℕ) := by exact_mod_cast hlow_nat
      have hcast : (((n - 5) * (n - 6) : ℕ) : ℝ) = ((n : ℝ) - 5) * ((n : ℝ) - 6) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num
      rw [hcast, Nat.cast_mul, Nat.cast_ofNat] at hlow_real
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 / 6)]
      have hmul : (1 - 11 / (n : ℝ) + 30 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / 6) =
          ((n : ℝ) - 5) * ((n : ℝ) - 6) / 6 := by
        field_simp
        ring
      rw [hmul]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Pi.div_apply]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hup_nat : 6 * ex n 4 ≤ n * n :=
        le_trans (six_mul_ex_four_le n) (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have hup_real : (6 * ex n 4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h : ((6 * ex n 4 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hup_nat
        simpa [sq] using h
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 / 6)]
      linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    positivity

end Erdos1076

module

public import FlagAreas.Surface.Uniform

/-! Spherical volume is invariant under the coordinatewise circle action. -/

open Filter Topology MeasureTheory Set Real ProbabilityTheory FlagAreas.Berger
open FlagAreas.Geometry hiding Torus
open FlagAreas.Dirichlet FlagAreas.Endpoint
open scoped NNReal Matrix.Norms.Operator

@[expose] public noncomputable section

namespace FlagAreas.Surface

variable {n : ℕ} {u : Coord n} {μ : Measure (Coord n)}

open UnitAddTorus Period Loop
open scoped Pointwise

def act (e : E n ≃ₗᵢ[ℝ] E n) (x : Sphere n) : Sphere n :=
  ⟨e x.val,mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans (mem_sphere_zero_iff_norm.mp x.2))⟩

theorem act_cont (e : E n ≃ₗᵢ[ℝ] E n) : Continuous (act e) :=
  (e.continuous.comp continuous_subtypeVal).subtype_mk _

theorem cone (e : E n ≃ₗᵢ[ℝ] E n) (A : Set (Sphere n)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (act e ⁻¹' A)) =
    e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
    rw [mem_preimage,map_smul]
    exact ⟨r,hr,_,⟨act e y,hy,rfl⟩,rfl⟩
  intro hx
  obtain ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩ := hx
  refine ⟨r,hr,_,⟨act e.symm y,?_,rfl⟩,?_⟩
  · have H : act e (act e.symm y) = y := Subtype.ext (e.apply_symm_apply _)
    rwa [mem_preimage,H]
  apply e.injective
  rw [map_smul]
  exact (congrArg (r • ·) (e.apply_symm_apply _)).trans he

theorem invariant (e : E n ≃ₗᵢ[ℝ] E n) :
    MeasurePreserving (act e) (sigma n) (sigma n) := by
  refine ⟨(act_cont e).measurable,?_⟩
  ext A hA
  rw [Measure.map_apply (act_cont e).measurable hA,sigma,smul_apply,smul_apply,
    area,Measure.toSphere_apply' _ ((act_cont e).measurable hA),Measure.toSphere_apply' _ hA,
    cone,e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]

def phase (v : Torus n) (i : Fin n) : ℂ := (AddCircle.toCircle (v i) : ℂ)

theorem phase_norm (v : Torus n) (i : Fin n) : ‖phase v i‖ = 1 :=
  Circle.norm_coe _

theorem phase_add (v w : Torus n) (i : Fin n) : phase (v+w) i = phase v i * phase w i := by
  simp [phase,AddCircle.toCircle_add]

theorem phase_wrap (v : Coord n) (i : Fin n) :
    phase (wrap v) i = Complex.exp (↑(2*π*v i) * Complex.I) := by
  simp [phase,wrap,AddCircle.toCircle_apply_mk,Circle.coe_exp]

def turn (v : Torus n) (x : E n) : E n := WithLp.toLp 2 (fun i => phase v i * x i)

theorem turn_add (v w : Torus n) (x : E n) : turn v (turn w x) = turn (v+w) x := by
  ext i : 1
  simp [turn,phase_add,mul_assoc]

theorem turn_zero (x : E n) : turn 0 x = x := by
  ext i : 1
  simp [turn,phase]

def rotation (v : Torus n) : E n ≃ₗᵢ[ℝ] E n where
  toFun := turn v
  invFun := turn (-v)
  left_inv x := by rw [turn_add,neg_add_cancel,turn_zero]
  right_inv x := by rw [turn_add,add_neg_cancel,turn_zero]
  map_add' x y := by ext i : 1;simp [turn,mul_add]
  map_smul' c x := by ext i : 1;simp [turn,Complex.real_smul,mul_left_comm]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [PiLp.norm_sq_eq_of_L2,turn,phase_norm]

theorem squared_act (v : Torus n) (x : Sphere n) :
    squared (act (rotation v) x) = squared x := by
  funext i
  change ‖phase v i * x.val i‖^2 = ‖x.val i‖^2
  rw [norm_mul,phase_norm,one_mul]

end FlagAreas.Surface

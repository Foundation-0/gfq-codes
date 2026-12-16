import Golden
import Channel

namespace Platypus

-- Diagonal input (p, 0, 1-p). The three weights are p/2, 1-p/2 and 1-p.
def opt : G := ⟨⟨5,-1⟩,n 5⟩
def aOpt : G := ⟨⟨5,-1⟩,n 10⟩
def bOpt : G := ⟨⟨5,1⟩,n 10⟩
def cOpt : G := ⟨⟨0,1⟩,n 5⟩
def ratio : G := ⟨⟨3,-1⟩,n 2⟩

theorem halfInput : aOpt +ₖ aOpt ≈ₖ opt := rfl
theorem total : opt +ₖ cOpt ≈ₖ rat 1 := rfl
theorem stationarity : cOpt *ₖ cOpt ≈ₖ aOpt *ₖ bOpt := rfl
theorem quadratic : rat 5 *ₖ opt *ₖ opt +ₖ rat 4 ≈ₖ rat 10 *ₖ opt := rfl
theorem ratioWeight : ratio *ₖ bOpt ≈ₖ aOpt := rfl
theorem ratioPhi : ratio *ₖ phi *ₖ phi ≈ₖ rat 1 := rfl
theorem factorA : aOpt *ₖ phi ≈ₖ cOpt := rfl
theorem factorB : cOpt *ₖ phi ≈ₖ bOpt := rfl
theorem logPhiCoeff : aOpt +ₖ bOpt ≈ₖ rat 1 := rfl
theorem logScaleCancel : aOpt +ₖ cOpt ≈ₖ bOpt := rfl

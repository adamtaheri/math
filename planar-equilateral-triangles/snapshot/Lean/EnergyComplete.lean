import EnergyExtract
import EnergyMerge
import EnergyIteration
import ShaoBridge

namespace Equi

theorem energyComplete : EnergyDecomposition :=
  decomposeOfSteps extraction mergeBound

theorem closed_of_local (p : PieceInverse) : ShaoClosed :=
  Referee.fromPieces energyComplete p

#print axioms energyComplete
#print axioms closed_of_local
end Equi

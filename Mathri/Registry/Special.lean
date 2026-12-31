/-
The families registered in modules of their own (`Mathri.Registry.Special.<Func>`): the special
functions, a library beside the one `Mathri.Registry` lists, printed by `MathriEmitSpecial.lean`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Registry.Special.Acot
public import Mathri.Registry.Special.Acoth
public import Mathri.Registry.Special.Acsc
public import Mathri.Registry.Special.Acsch
public import Mathri.Registry.Special.Agm
public import Mathri.Registry.Special.ArcDeg
public import Mathri.Registry.Special.ArcDeg64
public import Mathri.Registry.Special.Asec
public import Mathri.Registry.Special.Asech
public import Mathri.Registry.Special.BesselI
public import Mathri.Registry.Special.BesselIn
public import Mathri.Registry.Special.BesselJ
public import Mathri.Registry.Special.BesselJV
public import Mathri.Registry.Special.BesselK
public import Mathri.Registry.Special.BesselN
public import Mathri.Registry.Special.BesselV
public import Mathri.Registry.Special.Beta
public import Mathri.Registry.Special.Beta64
public import Mathri.Registry.Special.BetaincInv
public import Mathri.Registry.Special.BetaincReg
public import Mathri.Registry.Special.Cathetus
public import Mathri.Registry.Special.Chi
public import Mathri.Registry.Special.Ci
public import Mathri.Registry.Special.CompEllint1
public import Mathri.Registry.Special.CompEllint2
public import Mathri.Registry.Special.CompEllint3
public import Mathri.Registry.Special.CompEllint364
public import Mathri.Registry.Special.Cosm1
public import Mathri.Registry.Special.Cot
public import Mathri.Registry.Special.Cotpi
public import Mathri.Registry.Special.Csc
public import Mathri.Registry.Special.Dawson
public import Mathri.Registry.Special.Deg
public import Mathri.Registry.Special.Deg64
public import Mathri.Registry.Special.Digamma
public import Mathri.Registry.Special.Dilog
public import Mathri.Registry.Special.Dilog64
public import Mathri.Registry.Special.Ellint
public import Mathri.Registry.Special.Ellint3
public import Mathri.Registry.Special.Ellint364
public import Mathri.Registry.Special.Ellint64
public import Mathri.Registry.Special.Entr
public import Mathri.Registry.Special.Erfcinv
public import Mathri.Registry.Special.Erfcx
public import Mathri.Registry.Special.Erfi
public import Mathri.Registry.Special.Erfinv
public import Mathri.Registry.Special.Expint
public import Mathri.Registry.Special.Expint64
public import Mathri.Registry.Special.ExpintE1
public import Mathri.Registry.Special.ExpintE164
public import Mathri.Registry.Special.Expmx2
public import Mathri.Registry.Special.Exprel
public import Mathri.Registry.Special.Expx2
public import Mathri.Registry.Special.Fresnel
public import Mathri.Registry.Special.Fresnel64
public import Mathri.Registry.Special.GammaInc
public import Mathri.Registry.Special.GammaIncInv
public import Mathri.Registry.Special.Gd
public import Mathri.Registry.Special.Gd64
public import Mathri.Registry.Special.Gelu
public import Mathri.Registry.Special.Hypot3
public import Mathri.Registry.Special.Invgd
public import Mathri.Registry.Special.Invgd64
public import Mathri.Registry.Special.Jincpi
public import Mathri.Registry.Special.KlDiv
public import Mathri.Registry.Special.Lambertw0
public import Mathri.Registry.Special.Lambertw64
public import Mathri.Registry.Special.Lambertwm1
public import Mathri.Registry.Special.Lbeta
public import Mathri.Registry.Special.Log1pmx
public import Mathri.Registry.Special.LogNdtr
public import Mathri.Registry.Special.Logaddexp
public import Mathri.Registry.Special.Logaddexp64
public import Mathri.Registry.Special.Logcosh
public import Mathri.Registry.Special.Logcosh64
public import Mathri.Registry.Special.Logistic
public import Mathri.Registry.Special.Ndtr
public import Mathri.Registry.Special.Ndtri
public import Mathri.Registry.Special.Npdf
public import Mathri.Registry.Special.Powm1
public import Mathri.Registry.Special.Rcbrt
public import Mathri.Registry.Special.RelEntr
public import Mathri.Registry.Special.Rerf
public import Mathri.Registry.Special.Rgamma
public import Mathri.Registry.Special.RiemannZeta
public import Mathri.Registry.Special.Sec
public import Mathri.Registry.Special.Sech
public import Mathri.Registry.Special.Shi
public import Mathri.Registry.Special.Shi64
public import Mathri.Registry.Special.Si
public import Mathri.Registry.Special.Silu
public import Mathri.Registry.Special.Sinc
public import Mathri.Registry.Special.Sincos
public import Mathri.Registry.Special.Sincospi
public import Mathri.Registry.Special.Sincpi
public import Mathri.Registry.Special.Sinhc
public import Mathri.Registry.Special.Sinmx
public import Mathri.Registry.Special.Softmax2
public import Mathri.Registry.Special.Trigamma
public import Mathri.Registry.Special.Trigamma64
public import Mathri.Registry.Special.Xlog1py
public import Mathri.Registry.Special.Xlogy
public import Mathri.Registry.Special.Zeta

@[expose] public section

namespace Mathri.Registry

/-- The registrations of the modules `Mathri.Registry.Special.<Func>`, which `MathriEmitSpecial.lean`
prints. -/
def special : Entries := .join
  [acotEntries, acothEntries, acscEntries, acschEntries, agmEntries, arcDegEntries, arcDeg64Entries,
   asecEntries, asechEntries, besselIEntries, besselInEntries, besselJEntries, besselJVEntries,
   besselKEntries, besselNEntries, besselVEntries, betaEntries, beta64Entries, betaincInvEntries, betaincRegEntries,
   cathetusEntries,
   chiEntries, ciEntries, compEllint1Entries, compEllint2Entries, compEllint3Entries,
   compEllint364Entries, cosm1Entries, cotEntries, cotpiEntries, cscEntries, dawsonEntries,
   degEntries, deg64Entries, digammaEntries, dilogEntries, dilog64Entries, ellintEntries,
   ellint3Entries, ellint364Entries, ellint64Entries, entrEntries, erfcinvEntries, erfcxEntries,
   erfiEntries, erfinvEntries, expintEntries, expint64Entries, expintE1Entries, expintE164Entries,
   expmx2Entries, exprelEntries, expx2Entries, fresnelEntries, fresnel64Entries, gammaIncEntries,
   gammaIncInvEntries, gdEntries, gd64Entries, geluEntries, hypot3Entries, invgdEntries, invgd64Entries, jincpiEntries,
   klDivEntries, lambertw0Entries, lambertw64Entries, lambertwm1Entries, lbetaEntries,
   log1pmxEntries, logNdtrEntries, logaddexpEntries, logaddexp64Entries, logcoshEntries,
   logcosh64Entries, logisticEntries, ndtrEntries, ndtriEntries, npdfEntries, powm1Entries,
   rcbrtEntries, relEntrEntries, rerfEntries, rgammaEntries, riemannZetaEntries, secEntries,
   sechEntries, shiEntries, shi64Entries, siEntries, siluEntries, sincEntries, sincosEntries,
   sincospiEntries, sincpiEntries, sinhcEntries, sinmxEntries, softmax2Entries, trigammaEntries,
   trigamma64Entries, xlog1pyEntries, xlogyEntries, zetaEntries]

end Mathri.Registry

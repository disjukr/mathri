/-
Every row of the tail, checked for every mode, and the center.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Rows0
public import Mathri.Special.Erfinv.F64.AnyMode.Rows1
public import Mathri.Special.Erfinv.F64.AnyMode.Rows2
public import Mathri.Special.Erfinv.F64.AnyMode.Rows3
public import Mathri.Special.Erfinv.F64.AnyMode.Rows4
public import Mathri.Special.Erfinv.F64.AnyMode.Rows5
public import Mathri.Special.Erfinv.F64.AnyMode.Rows6
public import Mathri.Special.Erfinv.F64.AnyMode.Rows7
public import Mathri.Special.Erfinv.F64.AnyMode.Rows8
public import Mathri.Special.Erfinv.F64.AnyMode.Rows9
public import Mathri.Special.Erfinv.F64.AnyMode.Rows10
public import Mathri.Special.Erfinv.F64.Cert

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.Special.Erfinv Mathri.Special.Erfinv.F64 Mathri.Special.Erfinv.F64.Cert

theorem rows : ∀ i : ℕ, 3 ≤ i → i < 88 →
    ∃ e, rowOK Data.T i e = true ∧ e.okA = true ∧ rowDD Data.T i e = true
  | 3, _, _ => ⟨c3, r3, a3, dd3⟩
  | 4, _, _ => ⟨c4, r4, a4, dd4⟩
  | 5, _, _ => ⟨c5, r5, a5, dd5⟩
  | 6, _, _ => ⟨c6, r6, a6, dd6⟩
  | 7, _, _ => ⟨c7, r7, a7, dd7⟩
  | 8, _, _ => ⟨c8, r8, a8, dd8⟩
  | 9, _, _ => ⟨c9, r9, a9, dd9⟩
  | 10, _, _ => ⟨c10, r10, a10, dd10⟩
  | 11, _, _ => ⟨c11, r11, a11, dd11⟩
  | 12, _, _ => ⟨c12, r12, a12, dd12⟩
  | 13, _, _ => ⟨c13, r13, a13, dd13⟩
  | 14, _, _ => ⟨c14, r14, a14, dd14⟩
  | 15, _, _ => ⟨c15, r15, a15, dd15⟩
  | 16, _, _ => ⟨c16, r16, a16, dd16⟩
  | 17, _, _ => ⟨c17, r17, a17, dd17⟩
  | 18, _, _ => ⟨c18, r18, a18, dd18⟩
  | 19, _, _ => ⟨c19, r19, a19, dd19⟩
  | 20, _, _ => ⟨c20, r20, a20, dd20⟩
  | 21, _, _ => ⟨c21, r21, a21, dd21⟩
  | 22, _, _ => ⟨c22, r22, a22, dd22⟩
  | 23, _, _ => ⟨c23, r23, a23, dd23⟩
  | 24, _, _ => ⟨c24, r24, a24, dd24⟩
  | 25, _, _ => ⟨c25, r25, a25, dd25⟩
  | 26, _, _ => ⟨c26, r26, a26, dd26⟩
  | 27, _, _ => ⟨c27, r27, a27, dd27⟩
  | 28, _, _ => ⟨c28, r28, a28, dd28⟩
  | 29, _, _ => ⟨c29, r29, a29, dd29⟩
  | 30, _, _ => ⟨c30, r30, a30, dd30⟩
  | 31, _, _ => ⟨c31, r31, a31, dd31⟩
  | 32, _, _ => ⟨c32, r32, a32, dd32⟩
  | 33, _, _ => ⟨c33, r33, a33, dd33⟩
  | 34, _, _ => ⟨c34, r34, a34, dd34⟩
  | 35, _, _ => ⟨c35, r35, a35, dd35⟩
  | 36, _, _ => ⟨c36, r36, a36, dd36⟩
  | 37, _, _ => ⟨c37, r37, a37, dd37⟩
  | 38, _, _ => ⟨c38, r38, a38, dd38⟩
  | 39, _, _ => ⟨c39, r39, a39, dd39⟩
  | 40, _, _ => ⟨c40, r40, a40, dd40⟩
  | 41, _, _ => ⟨c41, r41, a41, dd41⟩
  | 42, _, _ => ⟨c42, r42, a42, dd42⟩
  | 43, _, _ => ⟨c43, r43, a43, dd43⟩
  | 44, _, _ => ⟨c44, r44, a44, dd44⟩
  | 45, _, _ => ⟨c45, r45, a45, dd45⟩
  | 46, _, _ => ⟨c46, r46, a46, dd46⟩
  | 47, _, _ => ⟨c47, r47, a47, dd47⟩
  | 48, _, _ => ⟨c48, r48, a48, dd48⟩
  | 49, _, _ => ⟨c49, r49, a49, dd49⟩
  | 50, _, _ => ⟨c50, r50, a50, dd50⟩
  | 51, _, _ => ⟨c51, r51, a51, dd51⟩
  | 52, _, _ => ⟨c52, r52, a52, dd52⟩
  | 53, _, _ => ⟨c53, r53, a53, dd53⟩
  | 54, _, _ => ⟨c54, r54, a54, dd54⟩
  | 55, _, _ => ⟨c55, r55, a55, dd55⟩
  | 56, _, _ => ⟨c56, r56, a56, dd56⟩
  | 57, _, _ => ⟨c57, r57, a57, dd57⟩
  | 58, _, _ => ⟨c58, r58, a58, dd58⟩
  | 59, _, _ => ⟨c59, r59, a59, dd59⟩
  | 60, _, _ => ⟨c60, r60, a60, dd60⟩
  | 61, _, _ => ⟨c61, r61, a61, dd61⟩
  | 62, _, _ => ⟨c62, r62, a62, dd62⟩
  | 63, _, _ => ⟨c63, r63, a63, dd63⟩
  | 64, _, _ => ⟨c64, r64, a64, dd64⟩
  | 65, _, _ => ⟨c65, r65, a65, dd65⟩
  | 66, _, _ => ⟨c66, r66, a66, dd66⟩
  | 67, _, _ => ⟨c67, r67, a67, dd67⟩
  | 68, _, _ => ⟨c68, r68, a68, dd68⟩
  | 69, _, _ => ⟨c69, r69, a69, dd69⟩
  | 70, _, _ => ⟨c70, r70, a70, dd70⟩
  | 71, _, _ => ⟨c71, r71, a71, dd71⟩
  | 72, _, _ => ⟨c72, r72, a72, dd72⟩
  | 73, _, _ => ⟨c73, r73, a73, dd73⟩
  | 74, _, _ => ⟨c74, r74, a74, dd74⟩
  | 75, _, _ => ⟨c75, r75, a75, dd75⟩
  | 76, _, _ => ⟨c76, r76, a76, dd76⟩
  | 77, _, _ => ⟨c77, r77, a77, dd77⟩
  | 78, _, _ => ⟨c78, r78, a78, dd78⟩
  | 79, _, _ => ⟨c79, r79, a79, dd79⟩
  | 80, _, _ => ⟨c80, r80, a80, dd80⟩
  | 81, _, _ => ⟨c81, r81, a81, dd81⟩
  | 82, _, _ => ⟨c82, r82, a82, dd82⟩
  | 83, _, _ => ⟨c83, r83, a83, dd83⟩
  | 84, _, _ => ⟨c84, r84, a84, dd84⟩
  | 85, _, _ => ⟨c85, r85, a85, dd85⟩
  | 86, _, _ => ⟨c86, r86, a86, dd86⟩
  | 87, _, _ => ⟨c87, r87, a87, dd87⟩
  | 0, h, _ | 1, h, _ | 2, h, _ => absurd h (by decide)
  | n + 88, _, h => absurd h (by omega)

theorem cen_okm : cenOKm Data.Z Cert.cen = true := by decide +kernel

end Mathri.Special.Erfinv.F64.AnyMode

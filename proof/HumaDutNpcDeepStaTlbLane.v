From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutStore HumaDutBus.
Import ListNotations NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutStq HumaDutStqStaBare HumaDutStqStaRequest.
Import StqStaRequest StqStaBare.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbMux.
Module NpcDeepStaTlbLane.
Import NpcDeepStaTlbMux.
Definition path_at i:=if Nat.eqb i 0 then a0 else if Nat.eqb i 1 then a1 else a2.
Record pins:=P { off:link; noncanon:link; hit:link; ok:link; hi:link; lo:link; unused1:link; lo1:link; lo2:link; code:link; unused2:link; out_:link; stage1:link; stage2:link; unused3:link; stage3:link; unused4:link; result:link }.
Definition wires i:=
  if Nat.eqb i 0 then P (L 92735 514 280) (L 92736 520 364) (L 92737 796 205) (L 96044 801 379) (L 285276 801 363) (L 285421 801 362) (L 369381 3 209) (L 285403 801 219) (L 285402 801 13) (L 285299 800 1001) (L 369382 3 210) (L 285405 801 626) (L 285404 801 450) (L 285296 801 399) (L 369304 3 132) (L 285295 801 382) (L 369303 3 131) (L 285294 801 365)
  else if Nat.eqb i 1 then P (L 93270 515 1) (L 93271 520 430) (L 93272 802 402) (L 96060 805 135) (L 284745 805 112) (L 284896 805 111) (L 369116 2 2243) (L 284878 805 86) (L 284877 805 56) (L 284771 805 19) (L 369117 2 2244) (L 284880 805 580) (L 284879 805 275) (L 284768 805 158) (L 369035 2 2162) (L 284767 805 138) (L 369034 2 2161) (L 284766 805 114)
  else P (L 94007 516 1) (L 94008 520 496) (L 94009 806 672) (L 96077 807 373) (L 284241 807 353) (L 284381 807 352) (L 368850 2 1977) (L 284364 807 332) (L 284363 807 311) (L 284264 807 290) (L 368851 2 1978) (L 284367 808 66) (L 284366 807 423) (L 284261 807 395) (L 368775 2 1902) (L 284260 807 376) (L 368774 2 1901) (L 284259 807 355).
Definition layout i:=let r:=wires i in let a:=path_at i in
 id (off r)=Stq.id (StqStaBare.direct (tr a)) /\ id (ok r)=Stq.id (ok_resp (tr a)) /\
 id (out_ r)=Stq.id (translated (tr a)) /\
 atwidth (off r) 1 /\ atwidth (noncanon r) 1 /\ atwidth (hi r) 1 /\ atwidth (result r) 32 /\
 drives (ok r) 1 (VExprBinOp VBinEq (join 2 1 (op (hi r)) (op (lo r))) (RV.lit 2 1)) /\
 drives (lo r) 1 (VExprCond (op (off r)) (RV.lit 1 1) (op (lo1 r))) /\
 bypassed 1 (lo1 r) (off r) (unused1 r) (lo2 r) /\
 drives (lo2 r) 1 (VExprCond (op (noncanon r)) (RV.lit 1 0) (tap_expr 1 (t (code r) 2 0))) /\
 proper 1 (t (code r) 2 0) /\
 bypassed 32 (out_ r) (off r) (unused2 r) (stage1 r) /\
 reject 32 (stage1 r) (noncanon r) (stage2 r) /\
 bypassed 32 (stage2 r) (off r) (unused3 r) (stage3 r) /\
 bypassed 32 (stage3 r) (noncanon r) (unused4 r) (result r).
Lemma checked i:(i<3)%nat -> layout i.
Proof. destruct i as [|[|[|i]]];intro I;try lia;vm_compute;repeat constructor;discriminate. Qed.
End NpcDeepStaTlbLane.

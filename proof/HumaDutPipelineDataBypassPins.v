From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
From Huma Require Import HumaDutPack HumaDutGuard HumaDutPipelineDataCompare HumaDutPipelineDataForm HumaDutWalkNextBarePhase HumaDutPtwNext HumaDutPc.
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutReadRoute HumaDutPtwNextDirect HumaDutPtwNextHit HumaDutNpcDeepLoadTlbPort HumaDutMatchDiagTrace HumaDutStqWrite HumaDutResultCheck HumaDutPipelineDataRelay.
From Huma Require Import HumaDutPipelineDataTag.
From Huma Require Import HumaDutPipelineDataBit HumaDutNpcDeepStaTlbWrite HumaDutPtwNextDWrite HumaDutStq.
From Huma Require Import HumaDutPipelineDataMatch HumaDutPipelineDataHeight HumaDutPipelineDataChain HumaDutPtwNextDport HumaDutPtwNextDFlow HumaDutNpcDeepLoadTlbChannel.
From Huma Require Import HumaDutPipelineDataVerified HumaDutPipelineDataBypassConsumed.
Module PipelineDataBypassPins.
Import PipelineDataBypassConsumed PipelineDataCompare NpcDeepStaTlbSource NativeStore.
Record wires:=Row {x:link;hi:link;y:link;both:link;mask:link;z:link;lo:link}.
Definition row i:=nth i [
Row (L 288716 568 581) (L 90500 541 333) (L 288718 565 124) (L 90499 552 66) (L 90496 42 364) (L 90497 11 222) (L 90498 541 332);
Row (L 287417 763 282) (L 91048 750 28) (L 287418 761 75) (L 91047 754 169) (L 91044 754 168) (L 91045 750 26) (L 91046 750 27);
Row (L 286866 784 268) (L 91594 783 183) (L 286867 784 238) (L 91592 784 53) (L 91589 784 52) (L 91590 783 181) (L 91591 783 182);
Row (L 286238 787 575) (L 92122 787 244) (L 286239 787 489) (L 92121 787 373) (L 92117 787 372) (L 92118 787 242) (L 92119 787 243);
Row (L 285655 795 11) (L 92664 794 763) (L 285656 794 864) (L 92663 794 814) (L 92660 794 813) (L 92661 794 761) (L 92662 794 762);
Row (L 285123 802 45) (L 93205 801 403) (L 285124 801 627) (L 93204 801 452) (L 93201 801 451) (L 93202 801 401) (L 93203 801 402);
Row (L 284594 806 191) (L 93929 805 162) (L 284595 805 581) (L 93928 805 277) (L 93925 805 276) (L 93926 805 160) (L 93927 805 161)] (Row (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0) (L 0 0 0)).
Definition active i:= if Nat.eqb i O then Tap 90061 1 None 130 1129 else ReadZero.t (prev(port i)) 122 61.
Definition depth i:= if Nat.eqb i O then Tap 271553 1 None 874 301 else ReadZero.t (prev(port i)) 122 50.
Definition left i o:= if Nat.eqb i O then ReadZero.t (L 236237 849 265) 20 o else ReadZero.t (prev(port i)) 122 (30+o).
Definition dif i o:=VExprBinOp VBinNEq (tap_expr 10 (left i o)) (tap_expr 10 (field_r i o)).
Definition pins i:=let a:=row i in
 proper 1 (active i) /\ proper 1 (depth i) /\ proper 10 (left i 10) /\ proper 10 (left i 0) /\ atwidth (mask a) 1 /\
 drives (refill i) 1 (VExprBinOp VBinLAnd (tap_expr 1 (active i)) (op (x a))) /\
 drives (x a) 1 (PipelineDataCompare.gate (hi a) (y a)) /\ drives (hi a) 1 (dif i 10) /\
 drives (y a) 1 (PipelineDataCompare.gate (both a) (mask a)) /\
 drives (both a) 1 (VExprBinOp VBinLAnd (op (z a)) (op (lo a))) /\
 drives (z a) 1 (wrap (RV.lit 32 0) (join 32 1 (RV.lit 31 0) (tap_expr 1 (depth i)))) /\
 drives (lo a) 1 (dif i 0).
Lemma checked i:(i<7)%nat -> pins i.
Proof. intro I. do 7 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
End PipelineDataBypassPins.

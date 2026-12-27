From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
Module NpcDeepJalIqCircuit.
Definition compare x c:=VExprBinOp VBinEq (tap_expr 7 (t x 32 0)) (RV.lit 7 c).
Definition decoded (f:link->Z->RV.expr->Prop) l :=
 let p:=path l in let x:=pin (inst l) in
 f (cj p) 1 (compare x 111) /\ f (jj p) 1 (la (op (en p)) (op (cj p))) /\
 f (cb p) 1 (compare x 99) /\ f (jb p) 1 (la (op (en p)) (op (cb p))) /\
 f (cr p) 1 (compare x 103) /\ f (jr p) 1 (la (op (en p)) (op (cr p))) /\
 f (inner p) 2 (VExprCond (op (jj p)) (RV.lit 2 3) (RV.lit 2 0)) /\
 f (mid p) 2 (VExprCond (op (jb p)) (RV.lit 2 1) (op (inner p))) /\
 f (pin (cls l)) 2 (VExprCond (op (jr p)) (RV.lit 2 2) (op (mid p))).
Definition computed (f:link->Z->RV.expr->Prop) l :=
 let p:=path l in let x:=pin (inst l) in
 f (jmask p) 32 (VExprBinOp VBinBAnd (Arb.fill (op (jj p))) (expr (fmt1 x))) /\
 f (bmask p) 32 (VExprBinOp VBinBAnd (Arb.fill (op (jb p))) (expr (fmt3 x))) /\
 f (imm p) 32 (VExprBinOp VBinBOr (op (jmask p)) (op (bmask p))) /\
 f (take p) 1 (VExprBinOp VBinLOr (op (jj p)) (op (jb p))) /\
 f (atpc p) 32 (VExprBinOp VBinAdd (node 160128) (RV.lit 32 (4*l))) /\
 f (dest p) 32 (VExprBinOp VBinAdd (op (atpc p)) (op (imm p))) /\
 f (pin (target l)) 32 (VExprCond (op (take p)) (op (dest p)) (RV.lit 32 0)).
Definition cached:=WbRobMask.eqn_at (WbRobMask.cache [504;506;508;511;513;485;517]%nat).
Lemma check l : 0<=l<8 -> decoded drives l /\ computed drives l.
Proof.
 intro B. assert (C: decoded cached l /\ computed cached l).
 { replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as i.
   do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. }
 unfold decoded,computed,cached,WbRobMask.eqn_at in C. rewrite !WbRobMask.cache_ok in C. exact C.
Qed.
Lemma taps l : 0<=l<8 -> atwidth (en (path l)) 1 /\ atwidth (pin (inst l)) 32.
Proof.
 intro X. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as i.
 do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia.
Qed.
End NpcDeepJalIqCircuit.

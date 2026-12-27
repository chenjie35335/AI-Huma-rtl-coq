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
From Huma Require Import HumaDutPrfEdge HumaDutLoadCore.
Import LoadLogic.
Module MatchWrite.
Record cell := Cell { outpin:link; next:link; guarded:link; filler:link; choice:link; enable:link; data:link }.
Definition payload r := t (data r) 146 114.
Definition certified r :=
  saves (outpin r) 32 (next r) /\
  drives (next r) 32 (keep 32 (op (guarded r))) /\
  drives (guarded r) 32 (VExprCond (node 2) (op (choice r)) (op (filler r))) /\
  input_at (id (filler r)) (page (filler r)) (idx (filler r)) /\
  drives (choice r) 32 (VExprCond (op (enable r)) (tap_expr 32 (payload r)) (op (outpin r))) /\
  atwidth (enable r) 1 /\ proper 32 (payload r).
Definition old st r := word st (id (outpin r)).
Definition update st r :=
  if flag st (id (enable r)) then pick st 32 (payload r) else old st r.
Lemma advance st after r :
  PrfEdge.timing st after -> certified r -> old after r = update st r.
Proof.
  intros (d & a & H & R & Z0 & J & U) (L & M & N & I & C & E & D).
  assert (T:atwidth (outpin r) 32) by (unfold atwidth,located;rewrite L;split;reflexivity).
  pose proof (PhysicalPc.get _ _ H _ _ _ _ T) as X.
  pose proof (good_tap d st H 32 _ ltac:(lia) D) as Y.
  pose proof (tap_bit _ _ H _ _ _ E) as F.
  destruct (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ C ltac:(lia) F Y X) as [B V].
  pose proof (Select.mux_value d st H _ _ _ _ _ _ _ _ N ltac:(lia) B Z0 V (R _ _ _ I)) as G.
  pose proof (masked_value d st H _ 32 (op (guarded r)) true _ M ltac:(lia) B Z0 G) as P.
  pose proof (width_of _ _ _ M) as W. rewrite (proj1 (typed _ _ H _ _ _ _ W)) in P.
  unfold old,word at 1. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ J U L W ltac:(lia)),P. reflexivity.
Qed.
End MatchWrite.

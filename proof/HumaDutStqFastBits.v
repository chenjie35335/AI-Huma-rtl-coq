From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
From Huma Require Import HumaDutArbInteger HumaDutArbResults HumaDutArbExec HumaDutArbIssue
  HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive HumaDutWbRobReply
  HumaDutStqDataTag HumaDutStqDataMatchTag HumaDutStqDataVersion.
Import LoadLogic.
From Huma Require Import HumaDutStqFastLate HumaDutExDivRoute.
Module StqFastBits.
Import StqFastLate.
(* No premature assertion that multiple hits must be mutually exclusive.
   For each previous lane only the additional set bits in the store
   payload matter. *)
Definition included w x y := Z.lor (x mod 2^w) (y mod 2^w) = y mod 2^w.
Definition safe (snapshots:nat->IFF) k a w y :=
 forall p l r, k = S p -> flag (fst (snapshots k)) PhysicalGuard.running = true ->
 In (l,r) WbRobExclusive.routes -> ArbResults.hit (fst (snapshots p)) a l r = true ->
 included w (ArbInteger.result (fst (snapshots p)) r) y.
Lemma absorb a b c : Z.lor (Z.lor a b) c = c <-> Z.lor a c = c /\ Z.lor b c = c.
Proof.
 split.
 - intro E. split.
   + rewrite <- E at 1. rewrite !Z.lor_assoc,Z.lor_diag. exact E.
   + rewrite <- E at 1. rewrite (Z.lor_comm a b),!Z.lor_assoc,Z.lor_diag,(Z.lor_comm b a). exact E.
 - intros [A B]. now rewrite <- Z.lor_assoc,B,A.
Qed.
Lemma fold xs w y : 0<=w ->
 (included w (fold_right Z.lor 0 xs) y <-> forall x, In x xs -> included w x y).
Proof.
 intro W. induction xs as [|x xs IH].
 - split;[contradiction|]. intro. unfold included.
   rewrite Zmod_0_l,Z.lor_0_l by (apply Z.pow_nonzero;lia). reflexivity.
 - cbn [fold_right In]. unfold included at 1.
   rewrite (StqDataWitness.low_or _ _ _ W),absorb. fold (included w x y).
   fold (included w (fold_right Z.lor 0 xs) y). rewrite IH.
   split;[intros [A B] z [<-|I];auto|intro C;split;[apply C;auto|intros;apply C;auto]].
Qed.
Lemma routes snapshots k a w y :
 (forall x, In x (replies snapshots k a) -> included w x y) <-> safe snapshots k a w y.
Proof.
 split.
 - intros F p l r -> R I H. apply F. cbn [replies]. rewrite R.
   exact (ExDivRoute.choose _ _ _ _ _ _ I H).
 - intros F x X. destruct k as [|p];[contradiction|]. cbn [replies] in X.
   destruct (flag _ _) eqn:R;[|contradiction].
   destruct (WbRobExclusive.from_lane _ _ _ _ _ X) as (l & r & I & A & ->).
   exact (F _ _ _ eq_refl R I A).
Qed.
Theorem exact_condition start env snapshots k a w y :
 DutTrace.legal start env snapshots k -> a<>0 -> 0<=w ->
 (included w (delayed snapshots k a) y <-> safe snapshots k a w y).
Proof.
 intros L NZ W. rewrite (history _ _ _ _ _ L NZ),(fold _ _ _ W). apply routes.
Qed.
End StqFastBits.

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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadBits
  HumaDutExLoadAudit HumaDutExLoadSteps HumaDutExLoadRob HumaDutExLoadTimeline
  HumaDutExLoadValue HumaDutStqWrite.
From Huma Require Import HumaDutExLoadWidth.
Module MemReadyFields.
Import StqWrite ExLoadTree.
Definition layout q :=
  find shape (ExLoadRob.start q + 103) 1 = Some Seen /\
  find shape (ExLoadRob.start q + 102) 1 = Some Wrap.
Lemma all : fold_right (fun n P => layout (Z.of_nat n) /\ P) True (seq 0 128).
Proof. vm_compute;do 128 (split;[repeat split|]);exact I. Qed.
Lemma fields q : 0<=q<128 -> layout q.
Proof.
  intro Q. assert (N : In (Z.to_nat q) (seq 0 128)) by (apply in_seq;lia).
  pose proof all as C. revert N C. generalize (seq 0 128).
  induction l as [|n ns IH];[contradiction|]. intros [E|N] [P R].
  - rewrite E,Z2Nat.id in P by lia. exact P.
  - now apply IH.
Qed.
Local Opaque shape.

Local Opaque shape.
Definition supported o w := (o=103 \/ o=102) /\ w=1.
Definition write st p o := if o =? 103 then word st (id (seen p))
  else pick st 1 (ExLoadWidth.field (ExLoadWidth.entry (meta p)) 177).
Lemma slice d st (H:observed d st) p q o w : valid p -> 0<=q<128 -> supported o w ->
  cut (ArbBus.val st (vector p)) (ExLoadRob.start q + o) w = write st p o.
Proof.
  intros V Q [[->| ->] ->]; destruct (fields _ Q) as [A B].
  - exact (ExLoadValue.piece d st H p (ExLoadRob.start q+103) 1 Seen V ltac:(unfold ExLoadRob.start;lia)
       ltac:(lia) ltac:(unfold ExLoadRob.start;lia) A).
  - exact (ExLoadValue.piece d st H p (ExLoadRob.start q+102) 1 Wrap V ltac:(unfold ExLoadRob.start;lia)
       ltac:(lia) ltac:(unfold ExLoadRob.start;lia) B).
Qed.
End MemReadyFields.

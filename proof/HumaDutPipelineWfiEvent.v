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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapLogic HumaDutTrapPriority HumaDutCapture
  HumaDutFenceBank HumaDutFence HumaDutEdge HumaDutPriority.
From Huma Require Import HumaDutFenceNextControl HumaDutWbBase HumaDutInput.
From Huma Require Import HumaDutFenceNextOrder HumaDutFenceNextDecode.
From Huma Require Import HumaDutFenceNextSlot HumaDutIrqFront HumaDutIrqExact
 HumaDutLoadHistory HumaDutReadTree HumaDutLoadFetch HumaDutFetchLine HumaDutModeTrace.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutFenceNextFetch HumaDutModeNextLegal HumaDutModeNextFault
 HumaDutRobWrite HumaDutInterrupt.
From Huma Require Import HumaDutPipelineWfiGate HumaDutPipelineWfiSystem HumaDutFaultGate.
Module PipelineWfiEvent.
Import RobFlags LoadDecode.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma illegal : PhysicalGuard.active st -> accepted st=true -> word st 209152=0x10500073 ->
 word st 214139=0 /\ word st 214080=0 /\ word st 214000=0 /\ word st 224209=0 /\
 PhysicalGuard.read d st 224069 (PipelineWfiGate.denied (word st 232776) (word st 232778)).
Proof.
 intros A J K. destruct (PipelineWfiSystem.system _ _ H K) as (X0&X1&X2&X3&D&Y).
 refine (conj X0 (conj X1 (conj X2 (conj X3 _)))).
  unfold accepted in J. apply andb_true_iff in J as [I E]. apply negb_true_iff in I.
  pose proof (FenceDecode.step d st H) as P. rewrite E in P.
  pose proof (FenceDecode.skip d st H) as U. rewrite I in U.
  assert (Q : PhysicalGuard.read d st 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
  pose proof (gate_and _ _ H 224027 824 160 209125 224016 _ _ ltac:(vm_compute;reflexivity) P Y) as D1.
  pose proof (gate_or _ _ H 224041 824 305 216371 224027 _ _ ltac:(vm_compute;reflexivity) D D1) as D2.
  pose proof (gate_and _ _ H 224056 824 450 104581 224041 _ _ ltac:(vm_compute;reflexivity) Q D2) as D3.
  pose proof (gate_drop _ _ H 224069 824 595 208728 224056 _ _ ltac:(vm_compute;reflexivity) U D3) as D4.
  exact D4.
Qed.
Lemma bad:PhysicalGuard.read d st 224069 true -> flag st 99521=true.
Proof.
 intro D4.
  pose proof (ReadRoute.bit_value _ _ _ _ D4) as L. unfold flag at 1 in L.
  destruct (PhysicalPc.get d st H 99521 1 831 429 ltac:(vm_compute;auto)) as [W _].
  change (0<=word st 99521<2) in W.
  unfold flag. apply Z.eqb_eq. destruct (Z.eq_dec (word st 99521) 0) as [N|N];[|lia].
  rewrite (ModeNextFault.no_illegal d st H N) in L.
  discriminate L.
Qed.
End Circuit.
End PipelineWfiEvent.

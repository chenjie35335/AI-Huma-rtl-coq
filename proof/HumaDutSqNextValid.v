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
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
Module SqNextValid.
Lemma found p k w : seen cache p k w = true -> 0 < w /\ located (pg p) (ix p) k w.
Proof.
 unfold seen,located. rewrite cached.
 destruct (row_at cells _ _) as [[j u c a e]|];[|discriminate].
 destruct a;[discriminate|]. rewrite !andb_true_iff,!Z.eqb_eq,Z.ltb_lt. tauto.
Qed.
Lemma muxed p c x y : mux146 cache p c x y = true ->
 drives p 146 (VExprCond c x y).
Proof.
 unfold mux146,drives. rewrite cached.
 destruct (row_at cells _ _) as [[k w b a e]|];[|discriminate].
 destruct b,a;try discriminate.
 repeat match goal with
 | |- context [match ?x with _ => _ end] => destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[[[[[-> ->] A] B] C] D] E].
 rewrite (sound _ _ A),(sound _ _ B),(sound _ _ C),(sound _ _ D),(sound _ _ E).
 reflexivity.
Qed.
Lemma held t k o w : latch cache t k o w = true ->
 row_at cells (pg (cell k)) (ix (cell k)) =
 Some (RV.Eqn k w true None (RV.resize w (slice (result146 t) 146 o w))).
Proof.
 unfold latch. rewrite cached.
 destruct (row_at cells _ _) as [[j u c a x]|];[|discriminate].
 destruct c,a;try discriminate. rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[-> ->] T]. rewrite (sound _ _ T). reflexivity.
Qed.
Lemma valid b l : (b<8)%nat -> (l<16)%nat -> inspect cache b l = true.
Proof.
 intros B L. pose proof SqNextAlloc.checked as A. cbv zeta in A.
 rewrite forallb_forall in A. specialize (A b ltac:(apply in_seq;lia)).
 rewrite forallb_forall in A. apply A. apply in_seq;lia.
Qed.
Lemma evaluate d st t tr : observed d st -> well cache t tr = true ->
 0 < StqPack.size tr /\ good d st (StqPack.size tr) (StqPack.expr tr) (pack st tr).
Proof.
 intro H. induction tr as [k w|a A b B];intro T;cbn [StqPack.size StqPack.expr pack].
 - destruct (found _ _ _ T) as [W P]. split;[exact W|].
   exact (good_tap d st H _ (Tap k w None (pg (which t k)) (ix (which t k))) W (conj P eq_refl)).
 - cbn [well] in T. rewrite !andb_true_iff,Z.ltb_lt in T.
   destruct T as [[X Y] L]. destruct (A X) as [U M]. destruct (B Y) as [V N].
   split;[lia|]. exact (LoadAddress.combine d st _ _ _ _ _ _ U (conj V L) M N).
Qed.
End SqNextValid.

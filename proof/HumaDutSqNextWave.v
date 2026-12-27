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
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNextWaves.
Import SqNextWaves.
From Huma Require Import HumaDutSqNextWaveCert.
Import SqNextWaveCert.
Module SqNextWave.
Definition alert st x := match source x with
 | Some p => flag_of st (enable x) && flag_of st p
 | None => false end.
Definition hit st xs := existsb (alert st) xs.
Lemma muxed x q : check_mux cache x q = true ->
 drives (out6 x) 6 (VExprCond (ref (enable x)) (push x) q).
Proof.
 unfold check_mux,drives. rewrite cached.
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
Lemma typed_pin p w : typed cache p w = true -> member (row_at cells) p w.
Proof.
 unfold typed,seen,member. rewrite cached.
 destruct (row_at cells _ _) as [[j u c a e]|];[|discriminate].
 destruct a;[discriminate|]. rewrite !andb_true_iff,!Z.eqb_eq. tauto.
Qed.
Lemma route_ok p w e : eqn cache p w e = true -> drives p w e.
Proof.
 unfold eqn,drives. rewrite cached.
 destruct (row_at cells _ _) as [[j u c a x]|];[|discriminate].
 destruct c,a;try discriminate. rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[-> ->] T]. rewrite (sound _ _ T). reflexivity.
Qed.
Definition pulse st x := match source x with Some p => flag_of st p | None => false end.
Lemma tail_bit x (b:bool) : cut (parts x (Z.b2z b) 5 1) 0 1 = Z.b2z b.
Proof. rewrite cut_split by lia. destruct b;reflexivity. Qed.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Local Notation E := (ev d st).
Lemma origin x : source_ok cache x = true -> E (src x) = value 1 (Z.b2z (pulse st x)).
Proof.
 unfold src,pulse,source_ok. destruct (source x);[|reflexivity].
 intro T. exact (StqWrite.flagbit d st H _ (typed_pin _ _ T)).
Qed.
Lemma update_low x u xs b :
 eqn cache (lo1 x) 1 (VExprBinOp VBinBOr (low u xs) (src x)) = true ->
 source_ok cache x = true -> E (low u xs) = value 1 (Z.b2z b) ->
 G 1 (ref (lo1 x)) (Z.b2z (b || pulse st x)).
Proof.
 intros R P B. split;[destruct (b || _);cbn;lia|].
 pose proof (origin _ P) as A.
 apply (compute _ _ H _ _ _ _ _ _ (route_ok _ _ _ R)).
 unfold ev,RV.resize,RV.cast in A,B |- *. cbn [evalExpr sfbits]. rewrite B,A.
 destruct b,(pulse st x);reflexivity.
Qed.
Lemma packed u xs :
 valid cache u xs = true ->
 let b := hit st xs || flag st (u+7) in
 (exists y, G 6 (wide u xs) y /\ cut y 0 1 = Z.b2z b) /\
 E (low u xs) = value 1 (Z.b2z b).
Proof.
 induction xs as [|x xs IH];intro T.
 - cbn [valid] in T. apply andb_true_iff in T as [X Y].
   pose proof (StqWrite.full d st H _ 5 ltac:(lia) (typed_pin _ _ X)) as V.
   pose proof (StqWrite.flagbit d st H _ (typed_pin _ _ Y)) as B.
   split;[|exact B].
   assert (L:G 1 (ref (base u 7)) (Z.b2z (flag st (u+7)))).
   { split;[destruct (flag st _);cbn;lia|exact B]. }
   eexists. split;[exact (LoadAddress.combine d st 5 1 _ _ _ _ ltac:(lia) ltac:(lia) V L)|].
   apply tail_bit.
 - cbn [valid] in T. rewrite !andb_true_iff in T.
   destruct T as [[[[[F D] P] A] M] T].
   destruct (IH T) as [[y [Y C]] U].
   pose proof (update_low _ _ _ _ A P U) as G0.
   pose proof (StqWrite.full d st H _ 5 ltac:(lia) (typed_pin _ _ D)) as G1.
   pose proof (LoadAddress.combine d st 5 1 _ _ _ _ ltac:(lia) ltac:(lia) G1 G0) as J.
   pose proof (StqWrite.flagbit d st H _ (typed_pin _ _ F)) as B.
   pose proof (mux d st H _ _ _ _ _ _ _ _ _ _ (muxed _ _ M) ltac:(lia) B J Y) as R.
   set (v := if flag_of st (enable x)
     then parts (word st (id (hi5 x))) (Z.b2z ((hit st xs || flag st (u+7)) || pulse st x)) 5 1
     else y).
   assert (Z0:cut v 0 1 = Z.b2z (hit st (x::xs) || flag st (u+7))).
   { unfold v. change (hit st (x::xs)) with (alert st x || hit st xs).
     assert (K:alert st x = (flag_of st (enable x) && pulse st x)).
     { unfold alert,pulse. destruct (source x);[reflexivity|now rewrite andb_false_r]. }
     rewrite K. destruct (flag_of st (enable x));[rewrite tail_bit|exact C].
     destruct (hit st xs),(flag st (u+7)),(pulse st x);reflexivity. }
   split;[exists v;exact (conj R Z0)|].
   assert (W:word st (id (out6 x))=v) by (exact (Stq.result _ _ H _ _ _ _ (muxed _ _ M) (proj2 R))).
   assert (L:member (row_at cells) (out6 x) 6).
   { unfold member. pose proof (muxed _ _ M) as Q. unfold drives in Q. rewrite Q;split;reflexivity. }
   pose proof (proj2 (fragment d st H _ 6 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) L)) as Z.
   unfold grab in Z. rewrite W,Z0 in Z. exact Z.
Qed.
End Circuit.
End SqNextWave.

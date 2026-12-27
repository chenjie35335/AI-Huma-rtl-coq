From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.

From Huma Require Import HumaDutExLoadPort HumaDutCapture HumaDutLdOwnerRead
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuPairs.
Import Select NpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineEpochArray HumaDutPipelineEpochAccess.
From Huma Require Import HumaDutPipelineEpoch HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutNpcDeepStaTlbPins HumaDutStqWrite.
From Huma Require Import HumaDutNpcDeepStaTlbLdArray.
Module NpcDeepStaTlbLdRead.
Import ExLoadPort NpcDeepStaTlbLdArray.
Local Opaque ExLoadArray.array.
Lemma read d st i:observed d st -> routed d st -> (14<=i<18)%nat ->
 0<=row st i<64 /\ pick st 7 (NpcDeepStaTlbPins.rob (lane i))=LdOwnerRead.index st (row st i).
Proof.
 intros H U I. destruct (checked _ I) as (P&A&C&X&M&Y&T&F).
 destruct (PipelineEpoch.decode _ _ H _ P) as [J N]. split;[exact J|].
 pose proof (compute _ _ H _ _ _ _ _ _ A N) as Ind.
 destruct (controls _ _ _ _ J Ind) as [Q [G L]].
 pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
 pose proof (ExLoadMeta.array_shift _ _ H _ _ J Q) as S.
 assert (V:0<=ExLoadArray.item st (row st i)<2^185) by (apply Z.mod_pos_bound;lia).
 pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
 pose proof (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ Y) Result) as W.
 assert (B:pick st 7 (NpcDeepStaTlbPins.rob (lane i))=StqWrite.cut (word st (id (outer (pins i)))) 178 7).
 { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;reflexivity. }
 rewrite B,W. pose proof (ExLoadArray.fields _ J) as D. unfold ExLoadArray.layout in D.
 rewrite !andb_true_iff in D. destruct D as [[[[[[[[D _] _] _] _] _] _] _] _].
 exact (ExLoadArray.field_value st _ _ _ _ 7 J D ltac:(lia) ltac:(lia)).
Qed.
End NpcDeepStaTlbLdRead.

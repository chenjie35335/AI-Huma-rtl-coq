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
Module PipelineEpoch.
Import PipelineEpochAccess PipelineEpochArray NpcDeepLdIqLsuPairs.
Definition epoch i:=id (storage (pins i)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma decode r:proper 6 (entry r) ->
 let q:=pick st 6 (entry r) in 0<=q<64 /\ ev d st (RV.resize 7 (idx_expr r))=value 7 (127-q).
Proof.
 intros P q. destruct (good_tap _ _ H 6 _ ltac:(lia) P) as [N S].
 fold q in N,S. change (0<=q<64) in N. split;[exact N|].
 unfold ev,idx_expr,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite S.
 assert (K : q=Z.of_nat (Z.to_nat q)) by lia. assert (M:(Z.to_nat q<64)%nat) by lia.
 rewrite K. remember (Z.to_nat q) as i. do 64 (destruct i;[reflexivity|]);lia.
Qed.
Lemma array_shift k q:0<=q<64 -> ev d st (low k 6)=value 6 (63-q) ->
 ev d st (RV.resize 4 (PipelineEpochAccess.shift k))=value 4 (item st q).
Proof.
 intros Q X. pose proof (proj2 (ArbBus.evaluate _ _ _ H available)) as A.
 change (ev d st (ArbBus.expr bank)=value 256 (ArbBus.val st bank)) in A.
 unfold ev,RV.resize,RV.cast,PipelineEpochAccess.shift in *. cbn [evalExpr sfbits]. rewrite A,X.
 change (Sret (HMapBits (szBAnd
    (Build_SZ (Z.shiftr (ArbBus.val st bank mod 2^256)
      ((((63-q) mod 2^6)*4) mod 2^32) mod 2^4) 4 false)
    (Build_SZ (2^4-1) 4 false))) = value 4 (item st q)).
 rewrite (Z.mod_small (63-q) (2^6) ltac:(lia)),(Z.mod_small ((63-q)*4) (2^32) ltac:(lia)).
 rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma access i:(14<=i<18)%nat -> routed d st ->
 0<=index st i<64 /\ word st (id (out_pin i))=item st (index st i).
Proof.
 intros I U. destruct (checked _ I) as (P&A&C&X&M&Y&T&F&_).
 destruct (decode _ P) as [J N]. split;[exact J|].
 pose proof (compute _ _ H _ _ _ _ _ _ A N) as Ind.
 destruct (ExLoadPort.controls d st _ _ J Ind) as [Q [G L]].
 pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
 assert (V:0<=item st (index st i)<2^4) by (apply Z.mod_pos_bound;lia).
 pose proof (compute _ _ H _ _ _ _ _ _ X (array_shift _ _ J Q)) as Raw.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
 exact (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ Y) Result).
Qed.
End Circuit.
Theorem fired init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 word (fst(s(S j))) (epoch i)=word (fst(s(S j))) (LdOwnerRead.ff (address (fst(s(S j))) i) 3).
Proof.
 intros L I. destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 destruct (DutEdge.at_edge _ _ _ _ L) as [f [J U]].
 destruct (access _ _ H i I R) as [B X].
 destruct (checked _ I) as (_&_&_&_&_&_&_&_&T).
 unfold address. unfold NpcDeepLdIqLsuPairs.index in B,X. rewrite (proj1 (registers _ _ _ _ _ L I)),(saved _ _ _ _ _ L B),<- X.
 exact (Capture.capture _ _ _ J U _ _ _ T).
Qed.
End PipelineEpoch.

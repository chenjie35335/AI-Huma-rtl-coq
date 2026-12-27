From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority.
From Huma Require Import HumaDutPipelineWriteWinner.
Import NpcDeepLdIqLsuPairs PipelineWritePriority.
From Huma Require Import HumaDutPipelineWriteEpoch.
Module PipelineWriteSelect.
Import PipelineWriteWinner PipelineWriteEpoch.
Local Opaque pin PipelineWritePriority.tap.
Section Select.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (Q:0<=q<64).
Lemma sample i (f:Z->nat->link) w e x:
 (14<=i<18)%nat -> 0<w -> Select.good d st w e x ->
 (forall j,(14<=j<18)%nat -> atwidth (f q j) w) ->
 drives (f q i) w (muxed q i f w e) ->
 word st (id (f q i))=if target st q i then x else if Nat.eqb i 14 then 0 else word st (id (f q (i-1)%nat)).
Proof.
 intros I W G A D.
 assert (U: Select.good d st w (old f q i w) (if Nat.eqb i 14 then 0 else word st (id (f q (i-1)%nat)))).
 { unfold old. destruct (Nat.eqb_spec i 14);[split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]|].
   exact (PhysicalPc.get _ _ H _ _ _ _ (A (i-1)%nat ltac:(lia))). }
 exact (ExLoadResponse.conditional _ _ H _ _ _ _ _ _ _ _ W D (gate _ _ _ H Q i I) G U).
Qed.
Definition best i j:=word st (id (hit q j))=1 /\ word st (id (ep q j))=word st (id (tag i)) /\
 action st q j=code st i.
Lemma through i j:(14<=i<=j /\ j<18)%nat -> valid st i=true -> address st i=q ->
 ~duplicate st i -> best i j.
Proof.
 intros J V A N. induction j as [|j IH];[lia|]. unfold best.
 pose proof (proj2 (proj2 (proj2 (proj2 (PipelineWriteEpoch.verified q Q))))) as R.
 destruct (R (S j) ltac:(lia)) as [T [G D]].
 rewrite (sample (S j) ep 4 (op (tag (S j))) (word st (id (tag (S j)))) ltac:(lia) ltac:(lia)
  (PhysicalPc.get _ _ H _ _ _ _ D) ltac:(intros m M;exact (width_of _ _ _ (proj1 (R m M)))) T).
 rewrite (sample (S j) hit 1 (RV.lit 1 1) 1 ltac:(lia) ltac:(lia) ltac:(split;[lia|reflexivity])
   ltac:(intros m M;exact (width_of _ _ _ (proj1 (proj2 (R m M))))) G).
 rewrite (PipelineWriteWinner.mux _ _ _ H Q (S j) ltac:(lia)).
 destruct (Nat.eq_dec i (S j)) as [E|E].
 - subst i. unfold target. rewrite V,A,Z.eqb_refl. repeat split.
 - assert (U:target st q (S j)=false).
   { unfold target. destruct (valid st (S j)) eqn:T1;[|reflexivity]. cbn [andb]. apply Z.eqb_neq. intro B.
     apply N. exists (S j). split;[lia|]. split;[lia|]. exact (conj T1 (eq_trans B (eq_sym A))). }
   rewrite U,(proj2 (Nat.eqb_neq (S j) 14) ltac:(lia)).
   replace (S j-1)%nat with j by lia. exact (IH ltac:(lia)).
Qed.
End Select.
End PipelineWriteSelect.

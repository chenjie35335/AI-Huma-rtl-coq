From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineWriteIndex HumaDutPipelineWriteDcl HumaDutPipelineWriteL3
 HumaDutStqFastTypeQBHeldFeedback HumaDutRobFlags.
From Huma Require Import HumaDutPipelineWriteRsPins.
Import PipelineWriteRsPins.
Module PipelineWriteRsMux.
Definition response st q i:=flag st (id (PipelineWriteL3.d (PipelineWriteL3.path i)))=true /\
 pick st 1 (PipelineWriteDcl.top i)=0 /\ PipelineWriteIndex.response st i=q /\
 pick st 4 (stamp i)=word st (LdOwnerRead.ff q 3).
Local Opaque pin.
Section Select.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (Q:0<=q<64).
Lemma compare_id i:(14<=i<18)%nat -> PhysicalGuard.read d st (id (test q i)) (pick st 6 (index i)=?q).
Proof.
 intro I. destruct (verified _ Q) as [_ [_ R]]. destruct (R i I) as (_&_&_&D).
 destruct (good_tap _ _ H 6 _ ltac:(lia) (proj1 (ports i I))) as [N X].
 unfold compare in D. destruct (q=?0) eqn:B.
 - apply Z.eqb_eq in B. subst q.
   apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,addr,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in X. rewrite X.
   set (u:=pick st 6 (index i)) in *. change (0<=u<64) in N.
   assert (A:u=Z.of_nat (Z.to_nat u)) by lia. assert (K:(Z.to_nat u<64)%nat) by lia.
   rewrite A. remember (Z.to_nat u) as n. clear - K. do 64 (destruct n;[reflexivity|]). lia.
 - exact (ExLoadAgSelect.equal _ _ H
    (let l:=test q i in Stq.Pin (id l) (ReadZero.page l) (idx l)) 6 (addr i) (RV.lit 6 q) _ q D
    (conj N X) ltac:(split;[lia|reflexivity])).
Qed.
Lemma recover i:(14<=i<18)%nat -> flag st (id (gate q i))=true ->
 pick st 4 (stamp i)=word st (LdOwnerRead.ff q 3) -> response st q i.
Proof.
 intros I F E.
 destruct (verified _ Q) as [_ [_ R]]. destruct (R i I) as (_&_&D&Y).
 destruct (ports _ I) as (_&_&J&B&A&C).
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ D (width_of _ _ _ A) (width_of _ _ _ Y) F) as [U V].
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ A B (width_of _ _ _ C) U) as [T W].
 rewrite (ReadRoute.bit_value _ _ _ _ (compare_id _ I)),Z.eqb_eq in V.
 split;[exact T|]. split;[|exact (conj V E)].
 assert (X:PhysicalGuard.read d st (id (snd (pair i))) (negb (pick st 1 (PipelineWriteDcl.top i)=?1))).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   pose proof (RobFlags.bit_at _ _ H _ J) as Z. unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *.
   rewrite Z. destruct (pick st 1 (PipelineWriteDcl.top i)=?1);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ X),negb_true_iff,Z.eqb_neq in W.
 pose proof (proj1 (good_tap _ _ H 1 _ ltac:(lia) J)) as P. lia.
Qed.
Lemma sample i (f:Z->nat->link) w e x:
 (14<=i<18)%nat -> 0<w -> Select.good d st w e x ->
 (forall j,(14<=j<18)%nat -> atwidth (f q j) w) ->
 drives (f q i) w (muxed q i f w e) ->
 word st (id (f q i))=if flag st (id (gate q i)) then x else if Nat.eqb i 14 then 0 else word st (id (f q (i-1)%nat)).
Proof.
 intros I W G A D.
 assert (U: Select.good d st w (old f q i w) (if Nat.eqb i 14 then 0 else word st (id (f q (i-1)%nat)))).
 { unfold old. destruct (Nat.eqb_spec i 14);[split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]|].
   exact (PhysicalPc.get _ _ H _ _ _ _ (A (i-1)%nat ltac:(lia))). }
 destruct (proj2 (proj2 (verified _ Q)) i I) as (_&_&T&_).
 exact (ExLoadResponse.conditional _ _ H _ _ _ _ _ _ _ _ W D (tap_bit _ _ H _ _ _ (width_of _ _ _ T)) G U).
Qed.
Lemma back i:(14<=i<18)%nat -> word st (id (hit q i))=1 ->
 word st (id (ep q i))=word st (LdOwnerRead.ff q 3) ->
 exists l,(14<=l<=i)%nat /\ response st q l.
Proof.
 induction i as [|i IH];[lia|]. intros I V E.
 pose proof (proj2 (proj2 (verified _ Q))) as R. destruct (R _ I) as [T [G _]].
 rewrite (sample (S i) ep 4 (tap_expr 4 (stamp (S i))) _ I ltac:(lia)
   (good_tap _ _ H 4 _ ltac:(lia) (proj1 (proj2 (ports _ I))))
   ltac:(intros m M;exact (width_of _ _ _ (proj1 (R m M)))) T) in E.
 rewrite (sample (S i) hit 1 (RV.lit 1 1) 1 I ltac:(lia) ltac:(split;[lia|reflexivity])
   ltac:(intros m M;exact (width_of _ _ _ (proj1 (proj2 (R m M))))) G) in V.
 destruct (flag st (id (gate q (S i)))) eqn:F.
 - exists (S i). split;[lia|exact (recover _ I F E)].
 - destruct (Nat.eqb_spec (S i) 14);[discriminate V|].
   replace (S i-1)%nat with i in V,E by lia.
   destruct (IH ltac:(lia) V E) as (l&B&A). exists l. split;[lia|exact A].
Qed.
End Select.
End PipelineWriteRsMux.

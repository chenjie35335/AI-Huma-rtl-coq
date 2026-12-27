From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid HumaDutRobFlags.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuLaunch HumaDutNpcDeepLdIqLsuPairs HumaDutNpcDeepLdIqLsuTlMux HumaDutNpcDeepLdIqLsuFault HumaDutPipelineLoadPaWire HumaDutPipelineLoadPaSelect HumaDutPipelineLoadPaMode HumaDutPipelineLoadPaMiss HumaDutPipelineLoadPaPort HumaDutPipelineLoadPaTransit HumaDutPipelineLoadUnique HumaDutPipelineLoadPending HumaDutStqFastTypeQPlain.
Module PipelineLoadPaDecide.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuPairs NpcDeepLdIqLsuTlMux.
Lemma taken d st q i:observed d st -> 0<=q<64 -> (14<=i<18)%nat -> target st q i=true ->
 flag st (id (hit (line1 i)))=true -> (forall l,(i<l<18)%nat -> target st q l=false) ->
 PipelineLoadPaSelect.hit st q=true.
Proof.
 intros H Q I T A U.
 assert (P:forall j,(i<=j<18)%nat -> fst(PipelineLoadPaWire.packet st q j)=true).
 { induction j as [|j IH];intros R;[lia|]. rewrite (PipelineLoadPaWire.packet_mux _ _ _ H Q (S j) ltac:(lia)).
   destruct (Nat.eq_dec i (S j)) as [<-|E].
   - rewrite T. unfold PipelineLoadPaWire.data. cbn [fst].
     destruct (PipelineLoadPaMode.pins _ I) as (X&_&_&_&Y&Z&_).
     rewrite (PipelineLoadPaMode.conjunction _ _ H _ _ _ X Y Z).
     apply andb_prop in T as [B _].
     assert (F:PipelineLoadPaMode.a (PipelineLoadPaMode.row i)=need (line1 i) /\
       PipelineLoadPaMode.b (PipelineLoadPaMode.row i)=hit (line1 i)).
     { assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;split;reflexivity. }
     rewrite (proj1 F),(proj2 F),A,B. reflexivity.
   - rewrite (U (S j) ltac:(lia)), (proj2 (Nat.eqb_neq (S j) 14) ltac:(lia)). replace (S j-1)%nat with j by lia. apply IH;lia. }
 pose proof (P 17%nat ltac:(lia)) as W. rewrite <- (PipelineLoadPaWire.actual st q Q) in W. exact W.
Qed.
Lemma responded d st i:observed d st -> (14<=i<18)%nat ->
 let r:=line1 i in (pick st 1 (v r)=?1)=true -> word st (id (loc r))<>1 ->
 (pick st 1 (ask r)=?1)=false \/ (flag st (id (need r))=true /\ (flag st (id (fault r))=true \/ flag st (id (hit r))=true)).
Proof.
 intros H I r E P. destruct (verified i I) as (_&_&_&_&V&A&_&H0&R&_&B&C&D&F&G).
 pose proof (tap_bit _ _ H _ _ _ R) as R0.
 pose proof (RobFlags.bit_at _ _ H _ A) as Y.
 pose proof (logical _ _ H _ _ _ _ _ B (RobFlags.bit_at _ _ H _ V) Y) as X.
 pose proof (logical _ _ H _ _ _ _ _ C X R0) as Z.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ 2 1 ltac:(lia) D R0
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as D0.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ 0 _ ltac:(lia) F (tap_bit _ _ H _ _ _ H0)
    ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D))) as F0.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ 0 ltac:(lia) G Y
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ F)) ltac:(split;[lia|reflexivity])) as G0.
 unfold r in *. rewrite G0,F0,D0 in P.
 rewrite (ReadRoute.bit_value _ _ _ _ X),(ReadRoute.bit_value _ _ _ _ Z),E.
 destruct (pick st 1 (ask (line1 i)) =?1);[right;split;[reflexivity|]|left;reflexivity].
 destruct (flag st (id (hit (line1 i))));[right;reflexivity|].
 destruct (flag st (id (resp (line1 i))));[left;reflexivity|exfalso;apply P;reflexivity].
Qed.
Theorem decision init env s j q:DutTrace.legal init env s (S j) -> StqFastTypeQPlain.no_atomic s (S j) ->
 (0<j)%nat -> 0<=q<64 -> PipelineLoadPaTransit.decis (fst(s(S j))) q=true ->
 PipelineLoadPaSelect.hit (fst(s j)) q=true \/ NpcDeepLdIqLsuFault.incoming (fst(s j)) q=1 \/
 exists i,(14<=i<18)%nat /\ index (fst(s j)) i=q /\ (pick (fst(s j)) 1 (v (line1 i))=?1)=true /\
 (pick (fst(s j)) 1 (ask (line1 i))=?1)=false.
Proof.
 intros L N J Q D. destruct (Frame.at_edge _ _ _ _ L) as [e Y].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d G].
 destruct (PipelineLoadPaPort.pick _ _ _ Y Q D) as (i&I&V&A&M).
 destruct (registers _ _ _ _ i L I) as (B&T&F).
 pose proof (NpcDeepLdIqLsuLaunch.issued _ _ _ G I (eq_trans (eq_sym F) V)) as R.
 assert (Eq:index (fst(s j)) i=q) by (unfold index;rewrite <-B;exact A).
 assert (Other:forall l,(i<l<18)%nat -> target (fst(s j)) q l=false).
 { intros l U. apply not_true_iff_false. unfold target. rewrite andb_true_iff,Z.eqb_eq.
   intros [W E]. apply (PipelineLoadUnique.unique _ _ _ _ _ L (PipelineLoadPending.exclusive _ _ _ _ L N j q ltac:(lia)) _ I V A).
   exact (transfer init env s j i l L I ltac:(lia) ltac:(lia) V (eq_trans E (eq_sym Eq)) W). }
 rewrite <- (proj1 (proj2 (proj2 (proj2 (verified _ I))))) in T.
 destruct (responded _ _ _ G I R ltac:(intros P;apply M;apply (PipelineLoadPaMiss.missed _ _ _ _ _ L I V);now rewrite T)) as [A0|[P Z]].
 - right;right. exists i. auto.
 - assert (X:target (fst(s j)) q i=true) by (unfold target;rewrite P,Eq,Z.eqb_refl;reflexivity).
   destruct Z as [Z|Z];[right;left;exact (last _ _ _ G Q i I X Z Other)|left;exact (taken _ _ _ i G Q I X Z Other)].
Qed.
End PipelineLoadPaDecide.

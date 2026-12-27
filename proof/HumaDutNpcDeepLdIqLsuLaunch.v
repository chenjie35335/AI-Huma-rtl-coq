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
Module NpcDeepLdIqLsuLaunch.
Import NpcDeepLdIqLsuHasData NpcDeepLdIqLsuValid NpcDeepLdIqLsuStage.
Lemma issued d st i:observed d st -> (14<=i<18)%nat ->
 let y:=line i in let r:=line1 i in
 flag st (id (enabled y))=true -> (pick st 1 (v r)=?1)=true.
Proof.
 intros H I y r E. destruct (verified i I) as (_&_&_&_&V&_&A&_&_&D&_).
 pose proof (logical _ _ H _ _ _ _ _ D (RobFlags.bit_at _ _ H _ V) (tap_bit _ _ H _ _ _ A)) as X.
 unfold y in E. rewrite (ReadRoute.bit_value _ _ _ _ X) in E. exact (proj1 (andb_prop _ _ E)).
Qed.
Lemma faulted d st i:observed d st -> (14<=i<18)%nat ->
 let r:=line1 i in (pick st 1 (v r)=?1)=true -> word st (id (loc r))=2 ->
 flag st (id (need r))=true /\ flag st (id (fault r))=true.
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
 destruct (pick st 1 (ask (line1 i)) =?1), (flag st (id (hit (line1 i)))), (flag st (id (resp (line1 i))));try discriminate P;split;reflexivity.
Qed.
Theorem pf init env s j i:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 let st:=fst(s j) in let aft:=fst(s(S j)) in
 flag aft (selected i)=true -> word aft (status i)=2 ->
 let r:=line1 i in flag st (id (need r))=true /\ flag st (id (fault r))=true /\
 word aft (id (held r))=pick st 6 (entry r).
Proof.
 intros L I st aft X Y r.
 destruct (Frame.at_edge _ _ _ _ L) as [e He].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (checked i I) as [W U].
 pose proof (all e aft _ He W (eq_trans (f_equal (flag aft) U) X)) as B.
 destruct (registers _ _ _ _ _ L I) as (Z&T&A).
 fold aft in A,T. rewrite A in B. rewrite T in Y.
 destruct (faulted _ _ i H I (issued _ _ i H I B) Y) as [F G]. exact (conj F (conj G Z)).
Qed.
End NpcDeepLdIqLsuLaunch.

From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutSpecMap HumaDutSpecTimeline.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBDLookup.
From Huma Require Import HumaDutStqFastTypeQBDEligible HumaDutStqFastTypeQBDLatest
 HumaDutStqFastTypeQBDRename HumaDutSpecZero HumaDutSpecZeroTrace HumaDutStqFastTypeQBDMux
 HumaDutMatchPath.
Module StqFastTypeQBDVersion.

Import StqFastTypeQBDLatest StqFastTypeQBDSample StqFastTypeQBDEligible.
Fixpoint read_at st b v :=
 match b with
 | O => StqFastTypeQBDLookup.mapped st v
 | S j => if SpecMap.hit st v j then SpecTimeline.allocation st j else read_at st j v
 end.
Lemma prior st b v : (forall j,(j<b)%nat -> SpecMap.hit st v j=false) ->
 read_at st b v=StqFastTypeQBDLookup.mapped st v.
Proof.
 induction b as [|b IH];[reflexivity|]. intro H. cbn [read_at]. rewrite (H b ltac:(lia)).
 apply IH. intros;apply H;lia.
Qed.
Lemma later st b v j : (j<b)%nat -> SpecMap.hit st v j=true ->
 (forall n,(j<n<b)%nat -> SpecMap.hit st v n=false) -> read_at st b v=SpecTimeline.allocation st j.
Proof.
 induction b as [|b IH];[lia|]. intros J A B. cbn [read_at]. destruct (Nat.eq_dec j b) as [->|].
 - now rewrite A.
 - rewrite (B b ltac:(lia)). apply IH;auto;[lia|intros;apply B;lia].
Qed.
Lemma zero init env s p b :
 DutTrace.legal init env s p -> (0<p)%nat -> (b<8)%nat -> read_at (fst(s p)) b 0=0.
Proof.
 intros L P I. destruct p;[lia|]. rewrite prior.
 - exact (proj1 (SpecZeroTrace.maintained _ _ _ _ L)).
 - intros j J. exact (SpecZero.no_hit _ _ _ _ j L ltac:(lia)).
Qed.
Theorem version init env s a b r p :
 DutTrace.legal init env s a -> RobEnqueue.active (fst(s a)) b ->
 sampling env s a b r p ->
 let st:=fst(s p) in let v:=StqFastTypeQBDLookup.rd st b in 0<=v<33 ->
 StqFastTypeQBDRename.selected st b=
   if flag st (id (StqFastTypeQBDMux.floating b)) then 0 else read_at st b v.
Proof.
 intros L A W st v V. pose proof (proj1 W) as T. pose proof (proj1 A) as I.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ p L ltac:(lia))) as [d H].
 destruct (flag st (id (StqFastTypeQBDMux.floating b))) eqn:F.
 - now rewrite (StqFastTypeQBDMux.mux d st b H I),F.
 - destruct (StqFastTypeQBDLatest.source d st b H I F V) as [(j&[B [J D]]&E)|[B E]].
   + rewrite E. symmetry. refine (later st _ v j B _ _).
     * exact (eq_trans (eq_sym (hit _ _ _ _ _ _ _ _ L A W B)) J).
     * intros n N. exact (eq_trans (eq_sym (hit _ _ _ _ _ _ _ n L A W ltac:(lia))) (D n N)).
   + rewrite E. symmetry. apply prior. intros j J.
     exact (eq_trans (eq_sym (hit _ _ _ _ _ _ _ _ L A W J)) (B j J)).
Qed.
End StqFastTypeQBDVersion.

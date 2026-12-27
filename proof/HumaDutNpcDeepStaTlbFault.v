From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDSolve.
From Huma Require Import HumaDutNpcDeepStaTlbPath.
From Huma Require Import HumaDutNpcDeepStaTlbChainPpn.
From Huma Require Import HumaDutNpcDeepStaTlbSource.
From Huma Require Import HumaDutNpcDeepStaTlbPropagate HumaDutNpcDeepStaTlbClear
 HumaDutNpcDeepStaTlbPort HumaDutPtwNextDFlow HumaDutPtwNext HumaDutPtwNextDirect HumaDutPtwNextValid.
Module NpcDeepStaTlbFault.
Import ArbBus PtwDPaths PtwDSolve NpcDeepStaTlbChainPpn.
Import NpcDeepStaTlbSource NpcDeepStaTlbPropagate NpcDeepStaTlbClear.
Definition rejected i:=nth i [L 90535 121 378;L 91082 121 379;L 91628 121 380;L 92156 121 381;
 L 92699 124 164;L 93239 124 165;L 93974 124 166] (L 0 0 0).
Lemma gates i:(i<7)%nat -> atwidth (rejected i) 1 /\
 drives (gate (port i)) 1 (VExprBinOp VBinLOr (node 271550) (op (rejected i))).
Proof. intro I. do 7 (destruct i;[split;vm_compute;auto|]);lia. Qed.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st) (F:flag st 271550=true).
Lemma base_false : sense st (90061,0)=false.
Proof.
 change (sense st (place (NpcDeepStaTlbPort.fulltap (L 90061 130 1129)) 0)=false).
 rewrite (NpcDeepStaTlbPort.sense_of d st (L 90061 130 1129) H ltac:(vm_compute;auto)).
 change (flag st 90061=false).
 destruct (flag st 90061) eqn:A;[|reflexivity].
 pose proof (proj1 (PtwDirect.hit _ _ H 90061 130 1129 90060 90058 104 724 129 697 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A)) as B.
 pose proof (proj2 (PtwDirect.hit _ _ H 90060 104 724 90033 90059 94 951 11 220 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) B)) as C.
 pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.invert _ _ H 90059 11 220 (node 271550) _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ H 271550 874 298 ltac:(vm_compute;auto)))) as T.
 rewrite T,F in C. discriminate.
Qed.
Lemma step i (I:(i<7)%nat):
 let x:=port i in let r:=relay_of x in
 (id(prev x)<>0 -> sense st (id(prev x),61)=false) ->
 sense st (fst(dest(body r)),61)=false.
Proof.
 intros x r P. destruct (row i I) as [[A B] C]. fold x r in A,B,C.
 pose proof (proj1 (forallb_forall _ _) correct r C) as M.
 unfold test in M. rewrite NpcDeepStaTlbPath.cached in M.
 refine (NpcDeepStaTlbPath.sound _ _ _ H U false _ _ _ _ _ M).
 2:{ intros a b []. }
 unfold choices. rewrite A,B. cbn [app In]. intros p [<-|X].
 - destruct (gates _ I) as [T D]. fold x in D.
   pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
    (tap_bit _ _ H 271550 874 298 ltac:(vm_compute;auto)) (tap_bit _ _ H _ _ _ T))) as Y.
   destruct (NpcDeepStaTlbSource.select _ _ x H
     (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 7 0 i) ltac:(lia)))) as (V&W&_&y&E).
   change (Z.testbit (word st (id (terminal x))) 60=false).
   rewrite E,Y,F. change (Z.testbit (val st (incoming x)) 60=false).
   rewrite at_bit by (try exact V;lia). unfold incoming.
   destruct (id(prev x)=?0) eqn:R;[exact base_false|]. apply P. now apply Z.eqb_neq.
 - destruct (id(prev x)=?0) eqn:Y;destruct X as [<-|[]];[exact base_false|]. apply P. now apply Z.eqb_neq.
Qed.
Lemma fault:sense st (284384,61)=false.
Proof.
 pose proof (step 0%nat ltac:(lia) ltac:(intro X; apply False_rect; apply X; reflexivity)) as B0.
 pose proof (step 1%nat ltac:(lia) (fun _=>B0)) as B1.
 pose proof (step 2%nat ltac:(lia) (fun _=>B1)) as B2.
 pose proof (step 3%nat ltac:(lia) (fun _=>B2)) as B3.
 pose proof (step 4%nat ltac:(lia) (fun _=>B3)) as B4.
 pose proof (step 5%nat ltac:(lia) (fun _=>B4)) as B5.
 pose proof (step 6%nat ltac:(lia) (fun _=>B5)) as B6.
 exact B6.
Qed.
End Logic.
Lemma good_write d st:observed d st -> routed d st -> flag st 90018=true ->
 PtwValid.ready st PtwValid.data_c=true /\ flag st 271550=false.
Proof.
 intros H U W.
 pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H 90018 807 400
   (tap_expr 1 (Tap 284384 122 (Some 61) 807 378)) (node 90017) _ _
   ltac:(vm_compute;reflexivity) (ctrl d st H (Tap 284384 122 (Some 61) 807 378) ltac:(split;[vm_compute;auto|cbn [size offset];lia]))
   (tap_bit _ _ H 90017 302 527 ltac:(vm_compute;auto)))) as T.
 rewrite T in W. apply andb_prop in W as [W _]. change (sense st (284384,61)=true) in W.
 split.
 - change (flag st 271556=true). destruct (flag st 271556) eqn:X;[reflexivity|].
   rewrite (proj1 (proj1 (PtwDFlow.no_response _ _ H U X))) in W. discriminate.
 - destruct (flag st 271550) eqn:X;[|reflexivity]. rewrite (fault _ _ H U X) in W. discriminate.
Qed.
End NpcDeepStaTlbFault.

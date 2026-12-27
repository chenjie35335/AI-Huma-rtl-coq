From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain.
From Huma Require Import HumaDutNpcBankCheck.

From Huma Require Import HumaDutNpcDeepStaTlbPropagate HumaDutNpcDeepStaTlbPort HumaDutPtwNextDFlow
 HumaDutPtwNext HumaDutPtwNextValid.
From Huma Require Import HumaDutNpcDeepStaTlbLane HumaDutNpcDeepStaTlbChannel HumaDutNpcDeepStaTlbConsumed
 HumaDutNpcDeepStaTlbHitWay HumaDutNpcDeepStaTlbPropagate HumaDutNpcDeepStaTlbFill.
From Huma Require Import HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbMode HumaDutPtwNextDport HumaDutPtwNextAligned HumaDutStqDataReg HumaDutNpcDeepStaTlbFault.
Module NpcDeepStaTlbForward.
Import PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepStaTlbPort NpcDeepStaTlbLane NpcDeepStaTlbChannel NpcDeepStaTlbHitWay.
Definition route i:=nth i [stage4;stage5;stage6] stage4.
Definition guards i:PtwDChoice.facts:=[((id(hit(wires i)),0),true)].
Definition test f g i:=let p:=route i in check f g (consumed p) (guards i) (Some (snd (dest p),0)).
Definition used:=map Z.to_nat [512;514;515;516;520;794;795;796;797;798;799;800;801;802;803;804;805;806;807].
Lemma verified:forallb (test (cache cells used) (cache inputs [2;3]%nat)) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma inactive d st i:observed d st -> routed d st -> (i<3)%nat -> cached st i=true ->
 flag st (id (NpcDeepStaTlbConsumed.consumed i))=false.
Proof.
 intros H U I K.
 pose proof (proj1 (forallb_forall _ _) verified i (proj2 (in_seq 3 0 i) ltac:(lia))) as G.
 unfold test in G. rewrite PtwDSolve.restore in G.
 assert (B:holds st (guards i)).
 { intros p b [E|[]]. injection E as <- <-.
   change (sense st (place (fulltap (hit (wires i))) 0)=true).
   rewrite (sense_of _ _ _ H (proj1 (controls i I))). exact K. }
 pose proof (PtwDChoice.sound _ _ H U _ _ _ B G) as X.
 apply PtwDFlow.low. destruct i as [|[|[|i]]];try lia; exact X.
Qed.

Definition check_bit i:=ReadZero.t (refill_data i) 122 61.
Definition condition i:=nth i [L 285655 795 11;L 285123 802 45;L 284594 806 191] (L 0 0 0).
Lemma gate i:(i<3)%nat -> proper 1 (check_bit i) /\ atwidth (condition i) 1 /\
 drives (refill i) 1 (VExprBinOp VBinLAnd (tap_expr 1 (check_bit i)) (op (condition i))).
Proof. intro I. do 3 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma clean d st i:observed d st -> routed d st -> (i<3)%nat ->
 flag st (id(refill i))=true -> flag st 271550=false.
Proof.
 intros H U I R. destruct (gate i I) as (T&X&K).
 rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H _ _ _ _ _ _ _ K (ctrl _ _ H _ T)
   (tap_bit _ _ H _ _ _ X))) in R. apply andb_prop in R as [A _].
 destruct (flag st 271550) eqn:F;[|reflexivity].
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 0%nat ltac:(lia) ltac:(intro P; apply False_rect; apply P; reflexivity)) as B0.
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 1%nat ltac:(lia) (fun _=>B0)) as B1.
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 2%nat ltac:(lia) (fun _=>B1)) as B2.
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 3%nat ltac:(lia) (fun _=>B2)) as B3.
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 4%nat ltac:(lia) (fun _=>B3)) as B4.
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 5%nat ltac:(lia) (fun _=>B4)) as B5.

 assert (Q:sense st (place (check_bit i) 0)=false).
 { do 3 (destruct i;[first [exact B3|exact B4|exact B5]|]);lia. }
 congruence.
Qed.
Lemma data d st i:observed d st -> routed d st -> (i<3)%nat ->
 flag st (id(refill i))=true ->
 let x:=word st (NpcDeepStaTlbSv32.xlat i) in bitSlice x 28 29=word st 271553 /\ bitSlice x 8 28=word st 271552.
Proof.
 intros H U I R x. destruct (facts _ I) as (A&S&X&Y&T).
 unfold bundle in A. rewrite !andb_true_iff in A. destruct A as [[[[[_ _] _] D] E] F].
 apply NpcBankCheck.drive_ok in D. apply NpcBankCheck.width_ok in E,F.
 pose proof (tap_bit _ _ H _ _ _ (proj1(proj2(proj2(proj2(proj2(links i I))))))) as Z0.
 rewrite R in Z0.
 assert (B:x=StqWrite.cut (word st (id(refill_data i))) 1 29).
 { unfold x. rewrite <-X. exact (MatchFtqBus.same _ _ _ _ _ (mux _ _ H _ _ _ _ _ _ _ true _ _ D ltac:(lia) Z0
     (good_tap _ _ H 29 (raw i) ltac:(lia) ltac:(split;[exact F|cbn [raw offset size];lia])) (PhysicalPc.get _ _ H _ _ _ _ E))). }
 change (StqWrite.cut x 28 1=word st 271553 /\ StqWrite.cut x 8 20=word st 271552).
 rewrite B,!StqDataReg.nested by lia. apply (NpcDeepStaTlbFill.fields _ _ _ H).
 destruct (NpcDeepStaTlbPropagate.paths _ _ H U) as (L&M&N&_).
 destruct i as [|[|[|i]]];try lia;[exact L|exact M|exact N].
Qed.
Theorem forwarded d st i:observed d st -> routed d st -> (i<3)%nat ->
 NpcDeepStaTlbMode.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 cached st i=true -> flag st (id(PtwDport.bypass(channel i)))=true ->
 PtwValid.ready st PtwValid.data_c=true /\ flag st 271550=false /\
 record st i=PtwAligned.packet st false /\
 let x:=word st (NpcDeepStaTlbSv32.xlat i) in bitSlice x 28 29=word st 271553 /\ bitSlice x 8 28=word st 271552.
Proof.
 intros H U I V M K B. destruct (links _ I) as (T&_&_&_&A&C&D).
 split.
 - change (flag st 271556=true). destruct (flag st 271556) eqn:F;[reflexivity|].
   pose proof (proj1 (Forall_forall _ _) (proj2 (PtwDFlow.no_response _ _ H U F)) _ T) as W. congruence.
 - assert (R:flag st (id(refill i))=true).
   { rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
     (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ C))), (inactive _ _ _ H U I K),orb_false_r in B. exact B. }
   refine (conj (clean _ _ _ H U I R) (conj _ (data _ _ _ H U I R))).
   unfold record. rewrite (PtwDport.drive _ _ _ H U T (enabled _ _ _ H I V M)).
   unfold PtwDport.payload. now rewrite B.
Qed.
End NpcDeepStaTlbForward.

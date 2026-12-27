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

From Huma Require Import HumaDutNpcDeepStaTlbPropagate HumaDutNpcDeepLoadTlbPort HumaDutPtwNextDFlow
 HumaDutPtwNext HumaDutPtwNextValid.
From Huma Require Import HumaDutNpcDeepLoadTlbLane HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepLoadTlbConsumed
 HumaDutNpcDeepLoadTlbHitWay HumaDutNpcDeepStaTlbPropagate HumaDutNpcDeepStaTlbFill.
From Huma Require Import HumaDutNpcDeepLoadTlbSv32 HumaDutNpcDeepStaTlbMode HumaDutPtwNextDport HumaDutPtwNextAligned HumaDutStqDataReg HumaDutNpcDeepStaTlbFault.
From Huma Require Import HumaDutArbBus.
Module NpcDeepLoadTlbForward.
Import PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepLoadTlbPort NpcDeepLoadTlbLane NpcDeepLoadTlbChannel NpcDeepLoadTlbHitWay.
Definition route i:=nth i [PtwDChain.stage0;PtwDChain.stage1;PtwDChain.stage2;PtwDChain.stage3] stage4.
Definition guards i:PtwDChoice.facts:=[((id(hit(wires i)),0),true)].
Definition test f g i:=let p:=route i in check f g (consumed p) (guards i) (Some (snd (dest p),0)).
Definition used:=map Z.to_nat [130;309;316;539;541;542;543;552;554;555;557;560;563;565;566;567;568;569;571;573;575;577;580;585;618;619;620;622;624;640;641;744;750;754;761;763;765;766;767;774;775;777;778;779;780;783;784;786;787;788;789;791;792;794].
Lemma verified:forallb (test (cache cells used) (cache inputs [2;3]%nat)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma inactive d st i:observed d st -> routed d st -> (i<4)%nat -> cached st i=true ->
 flag st (id (NpcDeepLoadTlbConsumed.consumed i))=false.
Proof.
 intros H U I K.
 pose proof (proj1 (forallb_forall _ _) verified i (proj2 (in_seq 4 0 i) ltac:(lia))) as G.
 unfold test in G. rewrite PtwDSolve.restore in G.
 assert (B:holds st (guards i)).
 { intros p b [E|[]]. injection E as <- <-.
   change (sense st (place (fulltap (hit (wires i))) 0)=true).
   rewrite (sense_of _ _ _ H (proj1 (controls i I))). exact K. }
 pose proof (PtwDChoice.sound _ _ H U _ _ _ B G) as X.
 apply PtwDFlow.low. destruct i as [|[|[|[|i]]]];try lia; exact X.
Qed.

Definition check_bit i:=if Nat.eqb i 0 then Tap 90061 1 None 130 1129 else ReadZero.t (refill_data i) 122 61.
Definition condition i:=nth i [L 288716 568 581;L 287417 763 282;L 286866 784 268;L 286238 787 575] (L 0 0 0).
Lemma gate i:(i<4)%nat -> proper 1 (check_bit i) /\ atwidth (condition i) 1 /\
 drives (refill i) 1 (VExprBinOp VBinLAnd (tap_expr 1 (check_bit i)) (op (condition i))).
Proof. intro I. do 4 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma clean d st i:observed d st -> routed d st -> (i<4)%nat ->
 flag st (id(refill i))=true -> flag st 271550=false.
Proof.
 intros H U I R. destruct (gate i I) as (T&X&K).
 rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H _ _ _ _ _ _ _ K (ctrl _ _ H _ T)
   (tap_bit _ _ H _ _ _ X))) in R. apply andb_prop in R as [A _].
 destruct (flag st 271550) eqn:F;[|reflexivity].
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 0%nat ltac:(lia) ltac:(intro P; apply False_rect; apply P; reflexivity)) as B0.
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 1%nat ltac:(lia) (fun _=>B0)) as B1.
 pose proof (NpcDeepStaTlbFault.step _ _ H U F 2%nat ltac:(lia) (fun _=>B1)) as B2.

 assert (Q:sense st (place (check_bit i) 0)=false).
 { destruct i as [|[|[|[|i]]]];try lia;[exact (NpcDeepStaTlbFault.base_false d st H F)|exact B0|exact B1|exact B2]. }
 congruence.
Qed.
Lemma data d st i:observed d st -> routed d st -> (i<4)%nat ->
 flag st (id(refill i))=true ->
 let x:=word st (NpcDeepLoadTlbSv32.xlat i) in bitSlice x 28 29=word st 271553 /\ bitSlice x 8 28=word st 271552.
Proof.
 intros H U I R x. destruct (facts _ I) as (A&S&X&Y&T).
 unfold bundle in A. rewrite !andb_true_iff in A. destruct A as [[[[[_ _] _] D] E] F].
 apply NpcBankCheck.drive_ok in D. apply NpcBankCheck.width_ok in E. apply NpcBankCheck.bus_ok in F.
 pose proof (ArbBus.evaluate _ _ _ H F) as G0.
 assert (F0:ArbBus.width (incoming i)=29) by (unfold incoming;destruct (Nat.eqb _ _);reflexivity). rewrite F0 in G0.
 pose proof (tap_bit _ _ H _ _ _ (proj1(proj2(proj2(proj2(proj2(links i I))))))) as Z0.
 rewrite R in Z0.
 assert (B:x=ArbBus.val st (incoming i)).
 { unfold x. rewrite <-X. exact (MatchFtqBus.same _ _ _ _ _ (mux _ _ H _ _ _ _ _ _ _ true _ _ D ltac:(lia) Z0
     G0 (PhysicalPc.get _ _ H _ _ _ _ E))). }
 destruct i as [|i].
 { rewrite B. split.
   - exact (ArbBus.slice _ _ _ 28 1 (Some (Tap 271553 1 None 874 301)) H F ltac:(lia) ltac:(lia) ltac:(change (28+1<=29);lia) eq_refl).
   - exact (ArbBus.slice _ _ _ 8 20 (Some (Tap 271552 20 None 874 300)) H F ltac:(lia) ltac:(lia) ltac:(change (8+20<=29);lia) eq_refl). }
 change (x=StqWrite.cut (word st (id(refill_data (Datatypes.S i)))) 1 29) in B.
 change (StqWrite.cut x 28 1=word st 271553 /\ StqWrite.cut x 8 20=word st 271552).
 rewrite B,!StqDataReg.nested by lia. apply (NpcDeepStaTlbFill.fields _ _ _ H).
 intros n P. rewrite <- (Z2Nat.id n ltac:(lia)). set (h:=Z.to_nat n). assert (J:(8<=h<29)%nat) by (unfold h;lia).
 pose proof (NpcDeepStaTlbPropagate.propagate d st 0%nat h H U ltac:(lia) J ltac:(intro Q; apply False_rect; apply Q; reflexivity)) as B0.
 pose proof (NpcDeepStaTlbPropagate.propagate d st 1%nat h H U ltac:(lia) J (fun _=>B0)) as B1.
 pose proof (NpcDeepStaTlbPropagate.propagate d st 2%nat h H U ltac:(lia) J (fun _=>B1)) as B2.
 destruct i as [|[|[|i]]];try lia;[exact B0|exact B1|exact B2].
Qed.
Theorem forwarded d st i:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 cached st i=true -> flag st (id(PtwDport.bypass(channel i)))=true ->
 PtwValid.ready st PtwValid.data_c=true /\ flag st 271550=false /\
 record st i=PtwAligned.packet st false /\
 let x:=word st (NpcDeepLoadTlbSv32.xlat i) in bitSlice x 28 29=word st 271553 /\ bitSlice x 8 28=word st 271552.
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
End NpcDeepLoadTlbForward.


From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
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

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExMulCapture HumaDutExLoadBits.

Import ExMulCapture.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutNpcDeepLdIqS2Priority.

From Huma Require Import HumaDutStqWrite.

Import ArbBus ExLoadBits.
From Huma Require Import HumaDutPipelineFillMshr.
Import PipelineFillMshr.
Module PipelineFillBits.
Section Read.
Variables d st:State.
Hypothesis H:observed d st.
Lemma lane_of a i:0<=i<8 -> valid (group a) ->
 test (val st (group a)) i=flag st (id (a i)).
Proof.
 intros I V. assert (X:field (group a) i 1=Some (Some (direct (a i) 1))).
 { assert (K:i=Z.of_nat (Z.to_nat i)) by lia.
   rewrite K. remember (Z.to_nat i) as l. do 8 (destruct l;[reflexivity|]);lia. }
 pose proof (ArbBus.slice d st (group a) i 1 (Some (direct (a i) 1)) H V ltac:(lia) ltac:(lia) ltac:(change (i+1<=8);lia) X) as E.
 unfold test. rewrite <- Reclaim.extract by lia. unfold StqWrite.cut in E. rewrite E. reflexivity.
Qed.
Lemma read a:atwidth a 8 -> models d st 8 (op a) (test (word st (id a))).
Proof. intro A. apply from_good. exact (PhysicalPc.get _ _ H _ _ _ _ A). Qed.
Lemma group_read a:valid (group a) -> models d st 8 (expr (group a)) (test (val st (group a))).
Proof. intro V. apply from_good. exact (evaluate _ _ _ H V). Qed.
Definition marked a i:=test (word st (id a)) i.
Lemma land a b c i:0<=i<8 -> atwidth a 8 -> atwidth b 8 -> drives c 8 (both (op a) (op b)) ->
 marked c i=marked a i && marked b i.
Proof.
 intros I A B C. exact (ExLoadBits.drive _ _ H _ 8 _ _ ltac:(lia) C
   (conjunction d st _ _ _ _ _ (read _ A) (read _ B)) i I).
Qed.
Lemma lnot a c i:0<=i<8 -> atwidth a 8 -> drives c 8 (invert (RV.resize 8 (op a))) ->
 marked c i=negb (marked a i).
Proof.
 intros I A C. exact (ExLoadBits.drive _ _ H _ 8 _ _ ltac:(lia) C (inverted d st _ _ _ (sized d st 8 _ _ ltac:(lia) (read _ A))) i I).
Qed.
Lemma encoded i:0<=i<8 -> flag st (id (choose i))=true -> word st 268484=i.
Proof.
 intros I Y. destruct (path _ I) as [D _].
 destruct (PhysicalPc.get _ _ H _ _ _ _ (proj1 routes)) as [R T].
 pose proof (join_value d st 4 4 (RV.lit 4 0) (op inputid) 0 _ ltac:(lia) ltac:(lia) eq_refl T) as V.
 change (0<=word st 268484<2^4) in R.
 assert (X:Select.good d st 8 widened (word st 268484)).
 { split;[lia|]. change (ev d st widened=value 8 (parts 0 (word st 268484) 4 4)) in V.
   assert (E:parts 0 (word st 268484) 4 4=word st 268484).
   { set (x:=word st 268484) in *. assert (K:x=Z.of_nat (Z.to_nat x)) by lia.
     rewrite K. remember (Z.to_nat x) as l. do 16 (destruct l;[reflexivity|]);lia. }
   now rewrite E in V. }
 destruct (i=?0) eqn:B.
 - apply Z.eqb_eq in B. subst i.
   assert (Z0:PhysicalGuard.read d st (id (choose 0)) (word st 268484=?0)).
   { apply (Frame.compute _ _ H _ _ _ _ _ _ D). destruct X as [U W].
     unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in W. rewrite W.
     change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (word st 268484 mod 2^8=?0))))=value 1 (Z.b2z (word st 268484=?0))).
     rewrite (Z.mod_small _ _ U). destruct (word st 268484=?0);reflexivity. }
   rewrite (ReadRoute.bit_value _ _ _ _ Z0) in Y. exact (proj1 (Z.eqb_eq _ _) Y).
 - assert (U:Select.good d st 8 (RV.lit 8 i) i).
   { split;[lia|]. assert (K:i=Z.of_nat (Z.to_nat i)) by lia.
     rewrite K. remember (Z.to_nat i) as l. do 8 (destruct l;[reflexivity|]);lia. }
   rewrite (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqS2Priority.equal _ _ H _ 8 _ _ _ _ D X U)) in Y.
   exact (proj1 (Z.eqb_eq _ _) Y).
Qed.
End Read.
End PipelineFillBits.

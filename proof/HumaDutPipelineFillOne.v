From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExLoadBits HumaDutExLoadResponse.

From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.

Import ArbBus.
From Huma Require Import HumaDutPipelineFillDispatch.
Import PipelineFillDispatch.

Module PipelineFillOne.
Definition port:=p 277041 470 675.
Definition avail:=
 Cat (Cat (Wire 1 (t pre 1244 621)) (Wire 1 (t pre 1244 1243)))
  (Cat (Cat (Wire 1 (t port 184 45)) (Wire 1 (t port 184 91)))
   (Cat (Wire 1 (t port 184 137)) (Wire 1 (t port 184 183)))).
Definition high:=p 194594 481 696.
Definition hi:=p 194591 485 187.
Definition lo:=p 194597 483 886.
Definition sel:=p 194593 482 583.
Definition invh:=p 194589 482 582.
Definition inch:=p 194590 483 884.
Definition invl:=p 194595 481 697.
Definition incl:=p 194596 482 584.
Definition priority e a b c:=drives a 6 (ExLoadBits.invert (RV.resize 6 e)) /\
 drives b 6 (VExprBinOp VBinAdd (op a) (RV.lit 6 1)) /\
 drives c 6 (ExLoadBits.both e (op b)).
Lemma wires:valid avail /\ atwidth high 6 /\ atwidth sel 1 /\
 priority (op high) invh inch hi /\ priority (expr avail) invl incl lo /\
 drives chosen 6 (VExprCond (op sel) (op hi) (op lo)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma unique x:0<=x<2^6 -> Z.testbit (Z.land x ((-x) mod 64)) 4=true ->
 Z.testbit (Z.land x ((-x) mod 64)) 5=false.
Proof.
 intros Q. assert (K:x=Z.of_nat (Z.to_nat x)) by lia. rewrite K. remember (Z.to_nat x) as i.
 do 64 (destruct i;[intro Y;try reflexivity;discriminate Y|]);lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma choice e a b c x:priority e a b c -> Select.good d st 6 e x ->
 Z.testbit (word st (id c)) 4=true -> Z.testbit (word st (id c)) 5=false.
Proof.
 intros (A&B&C) [Q F].
 assert (T:rd d st (id a)=value 6 (63-x)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   unfold ev,RV.resize,RV.cast,ExLoadBits.invert. cbn [evalExpr]. unfold ev in F. rewrite F.
   assert (K:x=Z.of_nat (Z.to_nat x)) by lia. rewrite K. remember (Z.to_nat x) as i.
   do 64 (destruct i;[reflexivity|]);lia. }
 assert (Y:rd d st (id b)=value 6 ((-x) mod 64)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ B).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold rd in T. rewrite T.
   change (value 6 (Z.land ((((63-x) mod 64+1) mod 64) mod 64) (Z.ones 6))=value 6 ((-x) mod 64)).
   rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small (63-x) 64) by lia.
   replace (63-x+1) with (-x+1*64) by lia. rewrite Z.mod_add by lia. reflexivity. }
 change (Z.testbit (word st (id c)) 4=true -> Z.testbit (word st (id c)) 5=false).
 assert (D:0<=(-x) mod 64<2^6) by (apply Z.mod_pos_bound;lia).
 pose proof (ExLoadBits.drive _ _ H _ 6 _ _ ltac:(lia) C (ExLoadBits.conjunction d st _ _ _ _ _
   (ExLoadBits.from_good d st 6 e x (conj Q F)) (ExLoadBits.from_good d st 6 (op b) _ (conj D Y)))) as Z0.
 pose proof (unique _ Q) as U. rewrite !Z.land_spec in U. unfold ExLoadBits.test in Z0.
 rewrite (Z0 4 ltac:(lia)),(Z0 5 ltac:(lia)). exact U.
Qed.
Lemma one:Z.testbit (word st 194599) 4=true -> Z.testbit (word st 194599) 5=false.
Proof.
 destruct wires as (X&U&S0&A&B&C).
 change (Z.testbit (word st (id chosen)) 4=true -> Z.testbit (word st (id chosen)) 5=false).
 rewrite (ExLoadResponse.conditional _ _ H _ 6 _ _ _ _ _ _ ltac:(lia) C (tap_bit _ _ H _ _ _ S0)
  (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj2 (proj2 A))))
  (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj2 (proj2 B))))).
 destruct (flag st (id sel));[exact (choice _ _ _ _ _ A (PhysicalPc.get _ _ H _ _ _ _ U))|exact (choice _ _ _ _ _ B (evaluate _ _ _ H X))].
Qed.
End Run.
End PipelineFillOne.

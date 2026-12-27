From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLine HumaDutWbRobMask
  HumaDutLoadAddress.
From Huma Require Import HumaDutWbRobStep HumaDutWbRobPending HumaDutWbRobRest HumaDutWbRobCapture HumaDutWbRobEdge HumaDutReclaim HumaDutCapture HumaDutRobDoneIndex HumaDutMatchFtqLogic.
From Huma Require Import HumaDutStqFastTypeQBFBits HumaDutWbRobReflect HumaDutResultCheck HumaDutStqFastTypeQPulse HumaDutStq HumaDutStqUpdate.
From Huma Require Import HumaDutStqFastTypeQBFCert HumaDutStqFastTypeQPeek HumaDutStqFastTypeQValid HumaDutStqFastTypeQBPayloadFault HumaDutStqArray HumaDutMemReadyQueue HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutStqFastTypeQBFRead .
Module StqFastTypeQBFChain.
Import WbRob WbRobMask WbRobStep Select.
Local Notation net := (row_at cells).
Import StqFastTypeQBFBits StqFastTypeQBFCert WbRobRest StqFastTypeQBFRead.
Module Pulse:=StqFastTypeQPulse.
Definition ld k:=nth k [L 282592 440 570;L 282565 440 566;L 282538 440 562;L 282514 440 558] (L 0 0 0).
Definition value_at st k:=if (k<?4)%nat then flag st (id (ld k)) else
 if (k<?7)%nat then received st (k-4) else false.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat) (d:State).
Hypothesis L0:DutTrace.legal start env s j.
Let st:=fst(s j).
Hypothesis H:observed d st.
Lemma data k: ev d st (StqFastTypeQBFCert.fresh k)=value 1 (Z.b2z (value_at st k)).
Proof.
 unfold value_at. destruct (k<?4)%nat eqn:A.
 - apply Nat.ltb_lt in A.
   assert (E:StqFastTypeQBFCert.fresh k=op (ld k) /\ atwidth (ld k) 1)
     by (do 4 (destruct k;[vm_compute;auto|]);lia).
   rewrite (proj1 E). exact (tap_bit _ _ H _ _ _ (proj2 E)).
 - apply Nat.ltb_ge in A. destruct (k<?7)%nat eqn:B.
   + apply Nat.ltb_lt in B. set (i:=(k-4)%nat). assert (I:(i<3)%nat) by (unfold i;lia).
     assert (E:StqFastTypeQBFCert.fresh k=StqUpdate.slice (Pulse.field i) 166 162 1)
       by (unfold i;do 7 (destruct k;[try reflexivity;lia|]);lia).
     assert (T:proper 1 (StqUpdate.read_field (Pulse.field i) 166 162))
       by (clear E;do 3 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia).
     destruct (good_tap _ _ H 1 _ ltac:(lia) T) as [V M].
     pose proof (fault _ _ _ _ _ L0 I) as X. fold st in X. rewrite E, <-X. unfold StqUpdate.slice. rewrite M.
     destruct (bool1 _ V) as [b ->]. destruct b;reflexivity.
   + apply Nat.ltb_ge in B. do 7 (destruct k;[lia|]). reflexivity.
Qed.
Lemma pre n k src ws ss:
 (n<128)%nat -> ready src -> chain net n k src ws ss ->
 incl ws winners -> prefix memo src ss=true ->
 pf st (WbRobPending.final_node src ss)=pf st src.
Proof.
 revert k src ss. induction ws as [|w ws IH];intros k src [|u us] N R C W B;
   try contradiction;[reflexivity|].
 destruct C as [[M [F D]] C]. cbn [prefix] in B. apply andb_prop in B as [T U].
 cbn [WbRobPending.final_node]. rewrite (IH (S k) (Next (out u)) us N (width_of _ _ _ D) C (fun x I=>W x (or_intror I)) U).
 rewrite (StqFastTypeQBFBits.step _ _ H src u (sel w n) _ false R (width_of _ _ _ M) F
   (StqFastTypeQBFCert.checked _ _ _ T) D
   (tap_bit _ _ H _ _ _ (selector_width _ _ (W _ (or_introl eq_refl)) N)) eq_refl).
 now rewrite andb_false_r,orb_false_r.
Qed.
Definition pulse us k:=exists m u,nth_error us m=Some u /\ flag st (id (change_en u))=true /\ value_at st (k+m)=true.
Lemma post k l us z:
 atwidth l 7 -> later net l us z -> tail_bits memo k l us=true ->
 pf st (Next l)=true \/ pulse us k -> pf st (Next z)=true.
Proof.
 revert k l. induction us as [|u us IH];intros k l R C T A.
 - cbn [later] in C. subst z. destruct A as [A|[[] [x [X _]]]];[exact A|discriminate|discriminate].
 - destruct C as [[G [_ [M [F D]]]] C]. cbn [tail_bits] in T. apply andb_prop in T as [V U].
   apply (IH (S k) (out (port u)) (width_of _ _ _ D) C U).
   rewrite (StqFastTypeQBFBits.step d st H (Next l) _ _ _ _ R (width_of _ _ _ M) F
     (StqFastTypeQBFCert.checked _ _ _ V) D (tap_bit _ _ H _ _ _ G) (data k)).
   destruct A as [A|[[|m] [v [E [P Q]]]]].
   + left. now rewrite A.
   + cbn in E. inversion E;subst v. left. rewrite Nat.add_0_r in Q. now rewrite P,Q,orb_true_r.
   + right. exists m,v. rewrite Nat.add_succ_r in Q. exact (conj E (conj P Q)).
Qed.
End Trace.
End StqFastTypeQBFChain.

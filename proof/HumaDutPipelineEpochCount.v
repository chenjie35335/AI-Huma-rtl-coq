From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineEpochStep HumaDutLdOwnerUpdate.

Module PipelineEpochCount.
Definition pulse st q:=Z.b2z (LdOwnerUpdate.allocated st q)+Z.b2z (PipelineEpochStep.launch st q).
Fixpoint total (s:nat->IFF) q (j:nat):Z:=match j with
 |O=>0
 |S p=>total s q p+pulse (fst(s p)) q
 end.
Definition count s q a b:=total s q b-total s q a.
Definition age (s:nat->IFF) q j:=word (fst(s j)) (LdOwnerRead.ff q 3).
Lemma limits st q:0<=pulse st q<=2.
Proof. unfold pulse. destruct (LdOwnerUpdate.allocated st q),(PipelineEpochStep.launch st q);cbn;lia. Qed.
Lemma range s q a b:(a<=b)%nat -> 0<=count s q a b<=2*Z.of_nat (b-a).
Proof.
 unfold count. induction b as [|b IH];intro T.
 - replace a with O by lia. cbn;lia.
 - destruct (Nat.eq_dec a (S b)) as [->|D];[lia|]. specialize (IH ltac:(lia)).
   pose proof (limits (fst(s b)) q). cbn [total]. lia.
Qed.
Lemma congruent init env s j q:DutTrace.legal init env s j -> 0<=q<64 ->
 age s q j mod 16=(age s q 0+total s q j) mod 16.
Proof.
 induction j as [|j IH];intros L Q;[cbn [total];rewrite Z.add_0_r;reflexivity|].
 pose proof (PipelineEpochStep.step _ _ _ _ _ L Q) as E.
 change (age s q (S j)=(age s q j+Z.b2z (LdOwnerUpdate.allocated (fst(s j)) q)+Z.b2z (PipelineEpochStep.launch (fst(s j)) q)) mod 16) in E.
 rewrite E,Z.mod_mod by lia. rewrite <-Z.add_assoc. fold (pulse (fst(s j)) q).
 cbn [total]. rewrite Z.add_assoc. rewrite <- Z.add_mod_idemp_l by lia.
 rewrite (IH (DutEdge.previous _ _ _ _ L) Q). now rewrite Z.add_mod_idemp_l by lia.
Qed.
Lemma lap init env s h q a b:DutTrace.legal init env s h -> 0<=q<64 ->
 (a<=h /\ b<=h)%nat -> age s q a=age s q b -> (16|count s q a b).
Proof.
 intros L Q T V.
 pose proof (congruent _ _ _ _ q (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) Q) as A.
 pose proof (congruent _ _ _ _ q (WbRobRetained.prefix _ _ _ _ b L ltac:(lia)) Q) as B.
 rewrite V,B in A.
 exists ((age s q 0+total s q b)/16 - (age s q 0+total s q a)/16).
 pose proof (Z.div_mod (age s q 0+total s q a) 16 ltac:(lia)).
 pose proof (Z.div_mod (age s q 0+total s q b) 16 ltac:(lia)). unfold count. lia.
Qed.
Lemma wrap init env s h q k j:DutTrace.legal init env s h -> 0<=q<64 ->
 (k<=j<h)%nat -> age s q k=age s q (S j) -> PipelineEpochStep.launch (fst(s j)) q=true ->
 exists m,1<=m /\ count s q k (S j)=16*m /\ 8*m<=Z.of_nat (S j-k).
Proof.
 intros L Q T E X.
 destruct (lap _ _ _ _ q k (S j) L Q ltac:(lia) E) as [m W].
 pose proof (range s q k j ltac:(lia)) as A.
 pose proof (range s q k (S j) ltac:(lia)) as B.
 assert (R:1<=pulse (fst(s j)) q) by (unfold pulse;rewrite X;destruct (LdOwnerUpdate.allocated _ _);cbn;lia).
 exists m. unfold count in *. cbn [total] in *. lia.
Qed.
End PipelineEpochCount.

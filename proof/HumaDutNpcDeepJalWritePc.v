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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutStqPack HumaDutLoadCore.
Import StqPack.
From Huma Require Import HumaDutMatchPort HumaDutPclenBank HumaDutNpc HumaDutMatchFtqRead HumaDutStq.
Import MatchPort PclenBank MatchFtqRead.
From Huma Require Import HumaDutPclenRead HumaDutStqUpdate HumaDutMatchFtqLatch.
From Huma Require Import HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutLoadAddress HumaDutPclenLatch.
Import LoadLogic MatchFtqBus.
From Huma Require Import HumaDutMatchFtqEdge HumaDutPclenMask HumaDutPclenBus.
Import MatchFtqMask MatchFtqEdge PclenRead PclenLatch PclenBus.
From Huma Require Import HumaDutNpcDeepJalDirection HumaDutNpcDeepJalTarget.

From Huma Require Import HumaDutNpcDeepMask HumaDutNpcDeepBus HumaDutNpcDeepStages HumaDutNpcDeepArray
 HumaDutNpcDeepStable HumaDutFtqPcBank HumaDutNpcDeepJalWriteEdge.

From Huma Require Import HumaDutNpcDeepJalWritePcMask HumaDutNpcDeepJalWriteBus.
Module NpcDeepJalWritePc.
Import FtqPcBank NpcDeepMask NpcDeepBus NpcDeepJalWritePcMask.
Definition position q l i:=i+(7-l)*32+start q.
Fixpoint insert st ps n l i v :=
 match ps with
 | [] => v
 | p::ps=>insert st ps (n+1) l i (if l=?n then Z.testbit (word st (id (data p))) i else v)
 end.
Definition input_pc st l:=nth (Z.to_nat l) (map (fun p=>word st (id (data p))) NpcDeepStages.stages) 0.
Lemma complete st l i v : 0<=l<8 ->
 insert st NpcDeepStages.stages 0 l i v=Z.testbit (input_pc st l) i.
Proof.
 intros L. assert (E:l=Z.of_nat (Z.to_nat l)) by lia. rewrite E. remember (Z.to_nat l) as a.
 do 8 (destruct a;[reflexivity|]);lia.
Qed.
Local Opaque vector.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation V := (good d st 16384).
Lemma same_width n : width n=NpcDeepJalWriteBus.width 32 n.
Proof. induction n;[reflexivity|cbn [width NpcDeepJalWriteBus.width];now rewrite IHn]. Qed.
Lemma same_copies x n : copies x n=NpcDeepJalWriteBus.copies 32 x n.
Proof. induction n;[reflexivity|cbn [copies NpcDeepJalWriteBus.copies];now rewrite IHn,same_width]. Qed.
Local Opaque copies NpcDeepJalWriteBus.copies.
Lemma step p a x q l i n : valid p a -> V a x -> 0<=q<64 -> 0<=l<8 -> 0<=i<32 ->
 correct p n -> 0<=n<8 -> q=tail st ->
 exists y,V (op(out p)) y /\ Z.testbit y (position q l i)=
 (if l=?n then Z.testbit (word st (id (data p))) i else Z.testbit x (position q l i)).
Proof.
 intros (S&M&D&Y) X Q L I C N F.
  pose proof (wiring _ _ H _ _ _ _ _ _ M ltac:(lia) (shifted _ _ H _ S)) as J.
  pose proof (repeat32 d st (op (data p)) _ 9 (PhysicalPc.get _ _ H _ _ _ _ D) ltac:(vm_compute;reflexivity)) as K.
  assert (W:0<16384) by lia.
  pose proof (wiring d st H _ _ _ _ _ _ Y W
    (set_bits d st 16384 W _ _ _ _ (clear_bits d st 16384 W _ _ _ _ J K)
      (clear_bits d st 16384 W _ _ _ _ (invert d st 16384 _ _ J) X))) as B.

 eexists. split;[exact B|]. unfold position.
 rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by (unfold start;lia).
 rewrite (at_lane _ _ H _ _ _ _ _ C N Q L I F).
 destruct (l=?n);[|reflexivity]. rewrite andb_true_l,andb_false_l,orb_false_r.
 replace (i+(7-l)*32+start q) with (i+((7-l)+(63-q)*8)*32) by (unfold start;lia).
 rewrite same_copies. apply NpcDeepJalWriteEdge.copy_bit;[lia|exact I|change (0<=i+((7-l)+(63-q)*8)*32<16384);lia].
Qed.
Lemma walk ps a x z q l i n : chain ps a -> V a x -> V vector z -> 0<=q<64 -> 0<=l<8 -> 0<=i<32 ->
 masks ps n -> 0<=n -> n+Z.of_nat (List.length ps)=8 -> writes st q=true ->
 Z.testbit (word st 332181) (position q l i) = insert st ps n l i (Z.testbit x (position q l i)).
Proof.
 revert a x n. induction ps as [|p ps IH];intros a x n C X Z0 Q L I M N E R.
 - pose proof (same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ C ltac:(lia)
      (tap_bit d st H 108082 360 183 ltac:(vm_compute;auto)) X Z0)) as B.
   unfold writes,enabled in R. apply andb_true_iff in R. rewrite B,(proj1 R). reflexivity.
 - cbn [List.length] in E.
   destruct (step _ _ _ _ _ _ _ (proj1 C) X Q L I (proj1 M) ltac:(lia)
      (proj1 (Z.eqb_eq _ _) (proj2 (proj1 (andb_true_iff _ _) R)))) as [y [Y K]].
   rewrite (IH _ _ (n+1) (proj2 C) Y Z0 Q L I (proj2 M) ltac:(lia) ltac:(lia) R),K. reflexivity.
Qed.
End Run.
End NpcDeepJalWritePc.

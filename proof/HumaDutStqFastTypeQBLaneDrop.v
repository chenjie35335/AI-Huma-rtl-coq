From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore
  HumaDutRetire HumaDutEdge HumaDutInput HumaDutRobDoneBase HumaDutRobDoneOccupancy
  HumaDutRobDoneCapacity HumaDutRobDoneRoom HumaDutRobDoneTally
  HumaDutResetDispatch HumaDutResetRename HumaDutRobDoneLaunch.
From Huma Require Import HumaDutReadZero HumaDutExLoadAgCheck HumaDutNpcNextCache HumaDutStq.
From Huma Require Import HumaDutPack HumaDutExLoadMaskCore HumaDutCsrIrq HumaDutReadRoute HumaDutRobDoneHead
 HumaDutRobDoneOffers HumaDutRobDoneEnqueue HumaDutRobDoneSpan HumaDutResetOffers HumaDutMatchDecodeBus
 HumaDutStateNextSource HumaDutWbRobEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextOnce.
From Huma Require Import HumaDutReclaim HumaDutStateNextUnique.
From Huma Require Import HumaDutStqFastTypeQBValid HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBOrigin HumaDutMatchPipeEdge HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBSiblings HumaDutRobDoneOffers HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBSpan HumaDutPc HumaDutStateNextOnehot HumaDutStateNextBalance HumaDutMatchFtqLogic HumaDutSelect HumaDutPack.
From Huma Require Import HumaDutStqFastTypeQBBlocked .
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutExLoadBits HumaDutCapture.
Module StqFastTypeQBLaneDrop.
Import Frame NativeStore Bus LoadLogic ReadZero Select ExLoadBits 
 StqFastTypeQBValid StqFastTypeQBBlocked StqFastTypeQBFireRoute StqFastTypeQBAlive MatchDecodeBus.
Definition sent_bus:=Select.tree 1 (op (go 7)) (op (go 6)) (op (go 5)) (op (go 4)) (op (go 3)) (op (go 2)) (op (go 1)) (op (go 0)).
Section Logic.
Context {d st} (H:observed d st).
Lemma dispatch_bits : models d st 8 sent_bus (fun i=>sent st (Z.to_nat i)).
Proof.
 assert (F:forall i,(i<8)%nat -> Select.good d st 1 (op (go i)) (Z.b2z (sent st i))).
 { intros i I.
   split;[destruct (sent st i);cbn;lia|exact (launched H i I)]. }
 destruct (Select.packed8 d st 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(lia)
   (F 7%nat ltac:(lia)) (F 6%nat ltac:(lia)) (F 5%nat ltac:(lia)) (F 4%nat ltac:(lia))
   (F 3%nat ltac:(lia)) (F 2%nat ltac:(lia)) (F 1%nat ltac:(lia)) (F 0%nat ltac:(lia))) as (_&_&z&E&T).
 exists z. split;[exact E|]. intros i I.
 assert (A:nth_error [Z.b2z (sent st 7);Z.b2z (sent st 6);Z.b2z (sent st 5);Z.b2z (sent st 4);
  Z.b2z (sent st 3);Z.b2z (sent st 2);Z.b2z (sent st 1);Z.b2z (sent st 0)] (7-Z.to_nat i)
   =Some (Z.b2z (sent st (Z.to_nat i)))).
 { assert (J:(Z.to_nat i<8)%nat) by lia. revert J. generalize (Z.to_nat i). intro n.
   do 8 (destruct n;[reflexivity|]);lia. }
 pose proof (proj2 (T _ _ A) 0 ltac:(lia)) as W.
 replace (0+8*1-(Z.of_nat (7-Z.to_nat i)+1)*1) with i in W by lia.
 rewrite W. destruct (sent st (Z.to_nat i));reflexivity.
Qed.
Lemma retain i : (i<8)%nat ->
 Z.testbit (word st 167821) (Z.of_nat i)=negb (sent st i).
Proof.
 intro I. pose proof (drive d st H (ReadZero.L 167821 527 201) 8 (invert (RV.resize 8 sent_bus)) _
 ltac:(lia) ltac:(vm_compute;reflexivity) (inverted _ _ _ _ _ (sized d st 8 _ _ ltac:(lia) dispatch_bits))
 (Z.of_nat i) ltac:(lia)) as T.
 change (Z.testbit (word st 167821) (Z.of_nat i)=negb (sent st (Z.to_nat (Z.of_nat i)))) in T.
 now rewrite Nat2Z.id in T.
Qed.
End Logic.
Lemma emptied start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 valid (fst (s (S j))) i=true ->
 MatchDecodeBus.take_decode (fst (s j))=false -> sent (fst (s j)) i=false.
Proof.
 intros L I V T.
 destruct (StqFastTypeQBAlive.prior _ _ _ _ _ L I V) as (P&F&M&A). set (st:=fst (s j)) in *.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (FF:Capture.ff 8 (Tap 256533 8 None 863 451) (Tap 330487 8 None 649 155)) by
  (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ H U _ _ _ FF) as Y.
 change (word (fst (s (S j))) 256533=word st 330487) in Y.
 unfold valid in V. rewrite Y in V.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (reset _ _ _ _ J) as [f [B R]]. fold st in B,R.
 rewrite (MatchDecodeBus.mask f st 330487 649 155 8 (node 330490) _ _ B R ltac:(vm_compute;reflexivity)
   ltac:(lia) (PhysicalPc.get f st B 330490 8 648 44 ltac:(vm_compute;auto))) in V.
 rewrite P in V.
 destruct (DutInput.at_edge _ _ _ _ J) as [g [D [N K]]].
 assert (E:row_at inputs 8 1199=Some (RV.Eqn 381795 8 false None (RV.resize 8 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 destruct (K _ _ _ E) as [x [_ W]]. rewrite (route g st x i D (eq_trans (N _ _ _ E) W) I),F,M,T in V.
 change (no_change st i=true) in V. apply andb_true_iff in V as [_ X].
 rewrite (retain B i I) in X. exact (proj1 (negb_true_iff _) X).
Qed.
End StqFastTypeQBLaneDrop.

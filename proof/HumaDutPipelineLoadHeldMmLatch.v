From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.

Module PipelineLoadHeldMmLatch.
Lemma selected init env s p:DutTrace.legal init env s p ->
 MatchDecodeBus.powered (env p)=true ->
 let st:=fst(s p) in
 word st 280430=(if flag st 194012 then word st 157109 else word st 271545) /\ word st 280439=(if flag st 194012 then word st 157125 else word st 271549).
Proof.
 intros T. destruct (DutInput.at_edge _ _ _ _ T) as [g [H [I J]]]. set (st:=fst(s p)) in *.
 assert (A:forall k w pn n,row_at inputs pn n=Some (RV.Eqn k w false None (RV.resize w (RV.lit 1 0))) ->
    good g st w (node k) (word (env p) k)).
 { intros k w pn n X. destruct (J _ _ _ X) as [z [B Z]].
   change (sfind k (env p)=value w z) in Z. unfold word. rewrite Z. split;[exact B|exact (eq_trans (I _ _ _ X) Z)]. }
 intros P. cbv zeta. fold st.
 assert (Run:ev g st (node 2)=value 1 1).
 { destruct (J _ _ _ Retire.reset_row) as [z [B Z]].
   change (0<=z<2) in B. change (sfind 2 (env p)=value 1 z) in Z.
   unfold MatchDecodeBus.powered,flag,word in P. rewrite Z in P. change ((z=?1)=true) in P.
   apply Z.eqb_eq in P. subst z. exact (eq_trans (I _ _ _ Retire.reset_row) Z). }
 assert (I2:row_at inputs 0 1=Some (RV.Eqn 2 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (W157109:atwidth (L 157109 620 824) 3) by (vm_compute;repeat constructor;discriminate).
 assert (W157125:atwidth (L 157125 624 292) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W194012:atwidth (L 194012 624 291) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W271545:atwidth (L 271545 874 293) 3) by (vm_compute;repeat constructor;discriminate).
 assert (W271549:atwidth (L 271549 874 297) 1) by (vm_compute;repeat constructor;discriminate).
 assert (I367437:row_at inputs 2 564=Some (RV.Eqn 367437 3 false None (RV.resize 3 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367438:row_at inputs 2 565=Some (RV.Eqn 367438 3 false None (RV.resize 3 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367443:row_at inputs 2 570=Some (RV.Eqn 367443 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (I367444:row_at inputs 2 571=Some (RV.Eqn 367444 1 false None (RV.resize 1 (RV.lit 1 0)))) by (vm_compute;repeat constructor;discriminate).
 assert (D280437:drives (L 280437 640 217) 1 (VExprCond (node 194012) (node 157125) (node 271549))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280437) as W280437.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) D280437 (tap_bit _ _ H _ _ _ W194012)
  (PhysicalPc.get _ _ H _ _ _ _ W157125) (PhysicalPc.get _ _ H _ _ _ _ W271549)) as X280437. cbv [id] in X280437.
 assert (D280438:drives (L 280438 641 673) 1 (VExprCond (RV.lit 1 1) (node 280437) (node 367443))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280438) as W280438.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ true _ _ ltac:(lia) D280438 eq_refl
  (PhysicalPc.get _ _ H _ _ _ _ W280437) (A _ _ _ _ I367443)) as X280438. cbv [id] in X280438.
 assert (D280439:drives (L 280439 642 894) 1 (VExprCond (node 2) (node 280438) (node 367444))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280439) as W280439.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ true _ _ ltac:(lia) D280439 Run
  (PhysicalPc.get _ _ H _ _ _ _ W280438) (A _ _ _ _ I367444)) as X280439. cbv [id] in X280439.
 assert (D280428:drives (L 280428 640 212) 3 (VExprCond (node 194012) (node 157109) (node 271545))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280428) as W280428.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) D280428 (tap_bit _ _ H _ _ _ W194012)
  (PhysicalPc.get _ _ H _ _ _ _ W157109) (PhysicalPc.get _ _ H _ _ _ _ W271545)) as X280428. cbv [id] in X280428.
 assert (D280429:drives (L 280429 641 669) 3 (VExprCond (RV.lit 1 1) (node 280428) (node 367437))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280429) as W280429.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ true _ _ ltac:(lia) D280429 eq_refl
  (PhysicalPc.get _ _ H _ _ _ _ W280428) (A _ _ _ _ I367437)) as X280429. cbv [id] in X280429.
 assert (D280430:drives (L 280430 642 891) 3 (VExprCond (node 2) (node 280429) (node 367438))) by (vm_compute;repeat constructor;discriminate).
 pose proof (width_of _ _ _ D280430) as W280430.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ true _ _ ltac:(lia) D280430 Run
  (PhysicalPc.get _ _ H _ _ _ _ W280429) (A _ _ _ _ I367438)) as X280430. cbv [id] in X280430.
 rewrite X280430,X280429,X280428,X280439,X280438,X280437.
 split;reflexivity.
Qed.
End PipelineLoadHeldMmLatch.

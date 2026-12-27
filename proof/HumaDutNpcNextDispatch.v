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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutNpcNextMux HumaDutIrqPolicy HumaDutIrqExact
 HumaDutCsrIrq HumaDutLdStep HumaDutRdStep HumaDutRedirect HumaDutDirectTrap
 HumaDutRedirectStep.
From Huma Require Import HumaDutNpcNextImm HumaDutNpcNextField HumaDutNpcNextStep.
From Huma Require Import HumaDutNpcNextControl HumaDutNpcNextBru HumaDutNpcNextCond HumaDutStq.
From Huma Require Import HumaDutNpcNextHistory HumaDutNpcNextRead HumaDutNpcNextTable
  HumaDutNpcNextPacket HumaDutNpcNextPort HumaDutNpcNextStage HumaDutNpcNextCapture
  HumaDutPrfEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcNextReplay HumaDutReadZero HumaDutWbRobRest HumaDutWbRobEdge
 HumaDutWbRobRetained HumaDutWbRobCapture HumaDutWbRobHistory HumaDutRobDoneProgress
 HumaDutSqNextReplay HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutRetire HumaDutInput.
From Huma Require Import HumaDutMatchDispatch.
From Huma Require Import HumaDutNpcNextExpect HumaDutNpcNextLife
 HumaDutSqNextDispatch HumaDutMatchTree HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchPath
 HumaDutSqNextEntries HumaDutStqWrite HumaDutRobDoneIndex.
Module NpcNextDispatch.
Import NpcNextExpect StqWrite MatchDispatch.
Lemma field d st r : observed d st -> MatchTree.well (MatchDispatch.layout r) ->
 let x := MatchTree.contents st (MatchDispatch.layout r) in cut x 16 3 = pick st 3 (f18 r).
Proof.
 intros H T x.
 assert (A:proper 3 (f18 r)).
 { cbn [MatchTree.well MatchDispatch.layout] in T. tauto. }
 pose proof (proj1 (good_tap d st H 3 _ ltac:(lia) A)) as X.
 unfold x. cbn [MatchTree.contents MatchTree.width_of_tree MatchDispatch.layout].
 repeat (rewrite cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
 rewrite cut_zero by lia. exact (Z.mod_small _ _ X).
Qed.
Import SqNextUpdate SqNextAlloc MatchMux.
Lemma decoded d st b l :
 observed d st -> (b<8)%nat -> (l<16)%nat ->
 let packet := packet st (route b l) in
 control (cut packet 0 5) = true -> group (cut packet 16 3) = true.
Proof.
 intros H B L. unfold packet. rewrite (SqNextDispatch.located b l B L).
 destruct (SqNextDispatch.routed b B) as [V P].
 destruct (SqNextDispatch.bank b) as [|p tail];[discriminate P|].
 assert (T : Forall (fun r => MatchTree.well (MatchDispatch.layout r)) (map src_lane (p::tail))).
 { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
 pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) T))) as A.
 change (rd d st (ReadZero.id (res p)) = value 146 (MatchMux.eval st (p::tail))) in A.
 rewrite (proj1 (typed _ _ H _ _ _ _ (ReadZero.width_of _ _ _ (proj1 V)))) in A.
 cbn [MatchPath.headbank]. unfold word. rewrite A.
 change (control (cut (MatchMux.eval st (p::tail)) 0 5) = true ->
   group (cut (MatchMux.eval st (p::tail)) 16 3) = true).
 unfold MatchMux.eval. destruct (chosen st (p::tail)) as [r|] eqn:E;[|discriminate].
 pose proof (selected st _ _ E) as R.
 pose proof (proj1 (Forall_forall _ _) T r R) as J.
 rewrite (proj1 (SqNextDispatch.layout_read _ _ _ H J)), (field _ _ _ H J).
 rewrite P in R. apply in_rev in R. exact (NpcNextExpect.lane _ _ _ H R).
Qed.
Definition a n := ReadZero.id (WbRobRest.fresh (WbRobEdge.entry n)).
Definition b n := Stq.id (payload (route (n mod 8) (n/8))).
Lemma compare : map a (seq 0 128) = map b (seq 0 128).
Proof. vm_compute. reflexivity. Qed.
Definition ty st n := word st (SqNextEntries.start (n mod 8) (n/8)+15).
Definition waiting st n := group (RobIndex.phy_pending st n).
Lemma allocate start env snapshots j n :
 DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
 let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
 WbRobEdge.replaced st n = true -> control (ty after n) = true -> waiting after n = true.
Proof.
 intros L N st after R.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 pose proof (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ L B I)) as Y.
 pose proof (WbRobCapture.outcome _ _ _ _ _ _ L (WbRobEdge.physical _ N)) as X.
 change (ty after n = SqNextUpdate.next st (route (n mod 8) (n/8)) 0 5 (ty st n mod 32)) in Y.
 change (RobIndex.phy_pending after n = if running st then
    if WbRobEdge.replaced st n then WbRobCapture.allocated st (WbRobEdge.entry n)
    else WbRobCapture.remaining st (WbRobEdge.entry n) else 0) in X.
 unfold waiting. rewrite Y,X. unfold next. rewrite (NpcNextLife.fire _ _ N),R.
 destruct (running st);[|discriminate].
 change (control (cut (word st (b n)) 0 5) = true -> group (cut (word st (a n)) 16 3) = true).
 rewrite (NpcNextLife.elem _ _ _ _ _ _ _ _ _ compare (NpcNextLife.nth n N) (NpcNextLife.nth n N)).
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 exact (decoded _ _ _ _ H B I).
Qed.
End NpcNextDispatch.

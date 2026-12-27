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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartTable.
From Huma Require Import HumaDutPipelineTrapDiagPorts.
From Huma Require Import HumaDutNpcNextPort.
Module PipelineTrapDiagLoad.
Import ReadZero NpcDeepJointOther WbRobRest NpcDeepPartTable PipelineTrapDiagPorts.
Definition loads n:=filter (fun u => id (filter_bits u) <? 89756) (suffix (WbRobEdge.entry n)).
Lemma values n:(n<128)%nat -> map WbRobLanes.select_load (loads n)=WbRobLanes.lanes.
Proof.
 intro N. set (f:=fun t=>map (fun u=>id(filter_bits u)) (filter (fun u=>id(filter_bits u) <? 89756) (suffix t))).
 assert (T:map f WbRobEdge.tails=List.repeat [89699;89713;89727;89742] 128) by (vm_compute;reflexivity).
 pose proof (f_equal (fun xs=>nth n xs (f WbRobEdge.dummy)) T) as M. cbn beta in M. rewrite map_nth,nth_indep with (d':=[89699;89713;89727;89742]),nth_repeat in M by (rewrite repeat_length;lia).
 unfold WbRobLanes.select_load. set (g:=fun m:Z=>nth (if m =? 89699 then 0 else if m =? 89713 then 1 else if m =? 89727 then 2 else 3) WbRobLanes.lanes (hd (WbRobLanes.Load (L 0 0 0) (L 0 0 0) 0) WbRobLanes.lanes)).
 pose proof (f_equal (map g) M) as Y. unfold f in Y. rewrite map_map in Y. exact Y.
Qed.
Lemma filled st xs a:lower st xs a=None -> a=None /\ forall p,In p xs -> NpcNextOrigin.writes st p=false.
Proof.
 revert a. induction xs as [|p ps IH];intros a V;[split;[exact V|intros y I;contradiction]|].
 destruct (IH _ V) as [P Q]. unfold update in P. destruct (NpcNextOrigin.writes st p) eqn:G;[discriminate|].
 split;[exact P|intros y [<-|I];auto].
Qed.
Lemma fired d st n:observed d st -> (n<128)%nat -> WbRobLoadFire.claims st n -> drive st n<>None.
Proof.
 intros H N (l&I&Fire&Eq).
 rewrite <-(values n N) in I. apply in_map_iff in I as [u [<- I]].
 destruct (NpcNextLowTable.lookup _ N) as (x&X&_).
 pose proof (NpcNextGates.entry _ _ _ _ _ _ _ n _ _ table X
   (nth_error_nth' (seq 0 128) 0%nat ltac:(rewrite length_seq;exact N))) as G.
 rewrite seq_nth in G by lia. cbn [Nat.add] in G.
 assert (J:In (id(change_en u),@None Z) (map pins (retained x))) by
  (rewrite G;unfold routed;apply in_or_app;right;apply in_map_iff;exists u;auto).
 apply in_map_iff in J as (p&P&T).
 unfold retained in T. apply filter_In in T as [T _].
 assert (A:In p (NpcNextOther.nodes x)) by (rewrite <- (firstn_skipn 10 (NpcNextOther.nodes x));apply in_or_app;now left).
 unfold loads in I. apply filter_In in I as [I S0].
 pose proof (WbRobLoadRows.member n u N I) as F.
 unfold WbRobLanes.checked in F. rewrite S0 in F. destruct F as [B C].
 destruct (WbRobLoadFire.valid u) as [M [V U]].
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ U)
     (WbRobLoadFire.compare _ _ H _ _ _ B V N)) as K.
 unfold drive. rewrite X. unfold ports,branch.
 destruct (NpcNextPort.hit st true (Z.of_nat n) && flag st (id (NpcNextPort.branch true)));[discriminate|]. destruct (NpcNextPort.hit st false (Z.of_nat n) && flag st (id (NpcNextPort.branch false)));[discriminate|].
 intro Q. pose proof (proj2 (filled _ _ _ Q) p A) as W.
 unfold pins in P. unfold NpcNextOrigin.writes in W. destruct (NpcNextOther.ctrl p);[discriminate|].
 injection P as P. rewrite P,(ReadRoute.bit_value _ _ _ _ K),Fire,Eq,Z.eqb_refl in W. discriminate.
Qed.
End PipelineTrapDiagLoad.

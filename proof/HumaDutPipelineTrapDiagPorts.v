From Huma Require Import HumaDutNpcNextPorts.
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
From Huma Require Import HumaDutNpcNextReplay HumaDutNpcNextOther HumaDutNpcNextLowTable HumaDutReadZero.
From Huma Require Import HumaDutNpcNextOrigin HumaDutNpcNextGates HumaDutNpcNextLife
 HumaDutNpcNextBru HumaDutLoadCore HumaDutUValue HumaDutWbRobEdge HumaDutRobDoneIndex.
Module PipelineTrapDiagPorts.
Import ReadZero NpcNextOther.
Definition get_or (a:option Z) z:=match a with Some y=>y|None=>z end.
Definition update st p (a:option Z):=
 if NpcNextOrigin.writes st p then Some (word st (id (payload p))) else a.
Fixpoint lower st (xs:list path) (a:option Z):=
 match xs with []=>a|p::ps=>lower st ps (update st p a) end.
Definition branch st n l (a:option Z):=
 if NpcNextPort.hit st l (Z.of_nat n) && flag st (id (NpcNextPort.branch l))
 then Some (word st (id (NpcNextPort.data l))) else a.
Definition ports st n p:=branch st n true (branch st n false (lower st (nodes p) None)).
Definition drive st n:=
 match nth_error NpcNextLowTable.table n with Some r=>ports st n r|None=>None end.
Section Edge.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Local Notation G:=(Select.good d st 32).
Lemma step prev p a z:certified prev p -> G (op prev) (get_or a z) ->
 G (op (out p)) (get_or (update st p a) z).
Proof.
 intros C P. unfold update. destruct (NpcNextOrigin.writes st p) eqn:W.
 - destruct C as (A&B&M&_). pose proof (tap_bit _ _ H _ _ _ A) as T.
   unfold NpcNextOrigin.writes in W. apply andb_true_iff in W as [W _]. rewrite W in T.
   exact (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ _ M ltac:(lia) T (get d st H _ _ _ _ B) P).
 - exact (NpcNextOther.step _ _ H U _ _ _ C W P).
Qed.
Lemma chain start xs a z:valid start xs -> G (op start) (get_or a z) ->
 G (op (endpoint start xs)) (get_or (lower st xs a) z).
Proof.
 revert start a. induction xs as [|p ps IH];intros start a V P;[exact P|].
 exact (IH _ _ (proj2 V) (step _ _ _ _ (proj1 V) P)).
Qed.
Lemma low n p:verified n p ->
 word st (id (result p))=get_or (lower st (nodes p) None) (NpcNextCapture.diag st n).
Proof.
 intros (B&A&V&E&R). pose proof (chain _ _ None (word st (id (base p))) V (get _ _ H _ _ _ _ A)) as C.
 rewrite E,B in C. exact (UValue.pin_value _ _ H _ _ _ _ R (proj2 C)).
Qed.
Lemma br n l s prev a z:NpcNextStage.wired l (Z.of_nat n) s prev -> (n<128)%nat ->
 G (op prev) (get_or a z) -> G (op (NpcNextStage.out s)) (get_or (branch st n l a) z).
Proof.
 intros W N P. unfold branch. destruct (NpcNextPort.hit st l (Z.of_nat n)) eqn:T.
 - destruct W as [C [M [D [I Y]]]].
   pose proof (NpcNextPort.select d st H _ _ _ C ltac:(lia)) as A. rewrite T in A.
   assert (BW:atwidth (NpcNextPort.branch l) 1) by (destruct l;vm_compute;auto).
   assert (DW:atwidth (NpcNextPort.data l) 32) by (destruct l;vm_compute;auto).
   pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) (tap_bit _ _ H _ _ _ BW)
    (get d st H _ _ _ _ DW) P) as X.
   pose proof (NpcNextStage.default_input _ _ H U _ _ _ _ _ D I A X) as J.
   pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true _ _ Y ltac:(lia) A J P) as F.
   destruct (flag st (id (NpcNextPort.branch l)));exact F.
 - exact (NpcNextStage.bypass _ _ H _ _ _ _ _ W ltac:(lia) T P).
Qed.
Lemma replay n r:(n<128)%nat -> nth_error NpcNextTable.table n=Some r ->
 NpcNextCapture.valid n r -> word st (id (NpcNextCapture.source r))=
  get_or (drive st n) (NpcNextCapture.diag st n).
Proof.
 intros N R [[L [A B]] _].
 destruct (NpcNextLowTable.lookup _ N) as (p&P&V).
 pose proof (NpcNextGates.entry _ _ _ _ _ _ _ _ _ _ NpcNextPorts.tables P R) as Eq.
 unfold NpcNextPorts.after_stage,NpcNextPorts.before_stage in Eq.
 pose proof (get _ _ H _ _ _ _ L) as X.
 pose proof (low n p V) as Y. rewrite Eq in Y. rewrite Y in X.
 pose proof (br n false _ _ _ _ A N X) as F.
 pose proof (br n true _ _ _ _ B N F) as T.
 unfold drive. rewrite P. exact (UValue.pin_value _ _ H _ _ _ _ (width_of _ _ _ (proj2 (proj2 (proj2 (proj2 B))))) (proj2 T)).
Qed.
End Edge.
End PipelineTrapDiagPorts.

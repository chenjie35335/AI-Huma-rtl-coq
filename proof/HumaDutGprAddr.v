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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutWbBase HumaDutNoWrite HumaDutInterrupt HumaDutReadTrace.
From Huma Require Import HumaDutDestTrace HumaDutRdLookup HumaDutRdPlan HumaDutRdStep HumaDutResultGraph.
Module GprAddr.
Local Opaque RdLookup.lookup.
Definition rd st x :=
  if ResultRd.trapped st then 0 else
  if LoadDecode.accepted st then
    match RdLookup.source st x with Some _ => bitSlice x 7 12 | None => 0 end
  else 0.
Definition needs prev st i n :=
  let r := rd st (FetchLine.instruction prev i) in
  if Nat.eqb n 67 then WB.writes (RobMask.writes prev i) (Dest.dest prev i mod 32) = negb (r =? 0)
  else r <> 0 -> Dest.dest prev i mod 32 = r.
Lemma dest_eq t r a :
  (WB.destination (negb t) a <> 0 -> r = WB.destination (negb t) a) ->
  WB.destination (negb t) a <> 0 -> r = a.
Proof. intros K E. specialize (K E). destruct t;[exfalso;apply E;reflexivity|exact K]. Qed.
Section Run.
Variables (start : State) (env : nat -> State) (snapshots : nat -> State * State) (j : nat).
Hypothesis L : DutTrace.legal start env snapshots (S j).
Lemma decode : let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in let i := Slots.slot (env (S j)) in PhysicalGuard.active st ->
  WB.destination (negb (ResultRd.trapped st)) (ResultPath.destination st (ResultPath.chosen st)) =
  rd st (FetchLine.instruction prev i).
Proof.
  intros st prev i A. unfold rd,WB.destination. destruct (ResultRd.trapped st);[reflexivity|].
  cbn [negb]. pose proof (proj1 (ResultRd.decode _ _ _ _ L A)) as R. change (word st 225341 = if ResultRd.supplied st then bitSlice (word st 209152) 7 12 else 0) in R.
  destruct (LoadDecode.accepted st) eqn:E.
  - destruct (Frame.at_edge _ _ _ _ L) as [d H].
    pose proof (LoadFetch.fetch _ _ _ _ L A) as Y.  change (word st 209152 = if LoadDecode.accepted st then LoadFetch.raw st i else 0) in Y. rewrite E in Y.
    pose proof (FetchLine.previous _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L))) as X.
     change (LoadFetch.raw st i = FetchLine.instruction prev i) in X. rewrite (RdLookup.chosen d st H A E),<- X,<- Y.
    destruct (RdLookup.source st (word st 209152)) as [v|] eqn:V;[|reflexivity].
    unfold RdLookup.source in V. rewrite (RdStep.supplied_when_selected d st v RdPlan.rows RdLookup.subset H E V) in R. exact R.
  - unfold ResultRd.supplied in R. rewrite E in R. destruct (ResultPath.chosen st);[exact R|reflexivity].
Qed.
Theorem on_trace n :
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (67<=n<=68)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> needs prev st i n) ->
  PhysicalEvent.passes st n.
Proof.
  intros st prev i N K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (ReadTrace.active_dec _ _ H) as [A|Q].
  2: { apply Forall_forall. intros p Y. apply (proj1 (Forall_forall _ _) (PhysicalGuard.disabled _ _ _ _ L Q)).
       apply in_concat. exists (nth n checker_ports []). split;[|exact Y]. apply nth_In.
       change (n<71)%nat. lia. }
  pose proof (proj1 (EdgeRetire.active_iff _ _ _ _ L) A) as E.
  specialize (K E). unfold needs,st,prev,i in K. rewrite <- (decode A) in K.
  pose proof (DutEdge.previous _ _ _ _ L) as V.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
  destruct (DestTrace.on_trace _ _ _ _ i V (proj1 (proj2 E)) I) as [X Y].
  pose proof (proj2 (Priority.capture _ _ _ _ L _ _ wen_checked wen_ff)) as W.
  pose proof (proj2 (Priority.capture _ _ _ _ L _ _ rd_addr_checked rd_addr_ff)) as R.
  change (DutTrace.signal st 104753 1 (prior prev i wen wen_in)) in W.
  change (DutTrace.signal st 104781 5 (prior prev i rd_addr rd_addr_in)) in R.
  change (prior prev i rd_addr rd_addr_in = Dest.dest prev i mod 32) in X.
  change (prior prev i wen wen_in = Z.b2z (Dest.write prev i)) in Y.
  rewrite X in R. rewrite Y in W.
  pose proof (RobMask.on_trace _ _ _ _ i V I (proj2 (proj2 E))) as Z.
  change (Dest.write prev i = RobMask.writes prev i) in Z. rewrite Z in W.
  pose proof (proj2 (ResultRd.decode _ _ _ _ L A)) as T.
  pose proof (proj1 (ResultPath.on_trace _ _ _ _ L)) as B.
  pose proof (read_at d st H 104753 1 105 119 _ ltac:(vm_compute;auto) W) as U.
  pose proof (read_at d st H 104781 5 105 120 _ ltac:(vm_compute;auto) R) as F.
  pose proof (read_at d st H 100663 1 832 344 _ ltac:(vm_compute;auto) T) as J.
  pose proof (read_at d st H 100712 5 843 442 _ ltac:(vm_compute;auto) B) as G.
  apply (Frame.pass d st H n ltac:(lia)).
  destruct H as [C O D P Z0].
  set (r := Dest.dest prev i mod 32) in *.
  set (a := ResultPath.destination st (ResultPath.chosen st)) in *.
  set (t := ResultRd.trapped st) in *.
  destruct (WB.enables d st C D (RobMask.writes prev i) r t a U F (proj1 R) J G (proj1 B)) as [M S].
  assert (n=67%nat \/ n=68%nat) as [-> | ->] by lia.
  - change (WB.writes (RobMask.writes prev i) r = negb (WB.destination (negb t) a =? 0)) in K.
    rewrite WB.writes_iff,<- K in S.
    change (DutTrace.signal st 362480 1 1 -> same d st (node 207928) (node 207943)).
    intro. unfold same,node. cbn [evalExpr]. unfold PhysicalGuard.read in M,S. rewrite M,S.
    eexists; eexists; repeat split; reflexivity.
  - change (WB.destination (negb t) a <> 0 -> r = WB.destination (negb t) a) in K.
    change (DutTrace.signal st 362482 1 1 -> same d st (node 104781) (node 100712)).
    intro L0. pose proof (WB.gate_write d st C O D P 362482 334308 103859 843%nat 656%nat 136%nat 843%nat 619%nat _
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) S L0) as En.
    rewrite WB.writes_iff, negb_true_iff, Z.eqb_neq in En.
    pose proof (dest_eq t r a K En) as B0.
    change (WbBase.pin d st 104781 5 r) in F. change (WbBase.pin d st 100712 5 a) in G.
    unfold same,node. cbn [evalExpr]. unfold WbBase.pin in F,G. rewrite F,G,B0.
    eexists; eexists; repeat split; reflexivity.
Qed.

End Run.
End GprAddr.

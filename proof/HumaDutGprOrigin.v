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
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutGprOriginDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
Module GprOrigin.
Import GprOriginCert GprOriginEdge GprOriginDispatch.
Definition packet_at (snapshots:nat->IFF) t n :=
  match WbRobOrigin.choice (fst (snapshots (S t))) n with
  | Some r => word (fst (snapshots t)) (MatchLatch.source r)
  | None => 0
  end.
(* One dispatch packet supplies all three fields. A dropped selector
   and a reset both leave a zero packet. *)
Fixpoint replay (snapshots:nat->IFF) j n :=
  match j with
  | O => 0
  | S k => match k with
    | O => 0
    | S t => let st:=fst (snapshots k) in
        if flag st PhysicalGuard.running then
          if WbRobEdge.replaced st n then packet_at snapshots t n else replay snapshots k n
        else 0
    end
  end.
Definition get z a := StqWrite.cut z (src a) (width a).
Lemma zero a : get 0 a = 0.
Proof. destruct a;reflexivity. Qed.
Lemma first start env snapshots :
  DutTrace.legal start env snapshots O -> flag (fst (snapshots O)) PhysicalGuard.running = false.
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
  destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
  destruct (Retire.reset_path _ _ false H (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))) as [_ Q].
  unfold flag,word. rewrite Q. reflexivity.
Qed.
Theorem history start env snapshots j n a :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  stored (fst (snapshots (S j))) n a = get (replay snapshots (S j) n) a.
Proof.
  induction j as [|j IH];intros L N;pose proof (DutEdge.previous _ _ _ _ L) as Q;
    rewrite (capture _ _ _ _ _ _ L N).
  - rewrite (first _ _ _ Q). symmetry. apply zero.
  - rewrite (incoming_field _ _ _ _ _ _ Q N),(IH Q N).
    cbn [replay]. destruct (flag (fst (snapshots (S j))) PhysicalGuard.running);[|symmetry;apply zero].
    destruct (WbRobEdge.replaced (fst (snapshots (S j))) n);[|reflexivity].
    unfold selected_value,packet_at. destruct (WbRobOrigin.choice (fst (snapshots (S j))) n);
      [reflexivity|symmetry;apply zero].
Qed.
Definition source (snapshots:nat->IFF) j i :=
  replay snapshots j (RobPhysical.index (fst (snapshots j)) i).
Theorem read start env snapshots j i a :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  StqWrite.cut (word (fst (snapshots (S j))) (Dest.row i)) (off a) (width a) =
    get (source snapshots (S j) i) a.
Proof.
  intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RobCursor.on_trace _ _ _ _ L) as V.
  rewrite (RobPhysical.read _ _ _ H V I). unfold source.
  set (st := fst (snapshots (S j))). set (n:=RobPhysical.index st i).
  assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
  rewrite <- (history _ _ _ _ _ a L N).
  assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (B:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  exact (SqNextFields.read d st H (n mod 8) (n/8) (off a) (key n a) (width a) A B
    ltac:(destruct a;reflexivity)).
Qed.
Definition destination z exception irq :=
  let r := get z Address in
  WB.destination ((get z Permit =? 1) && negb exception && negb irq &&
    negb (get z Suppress =? 1) && negb (r =? 0) && (r <? 32)) (r mod 32).
Theorem exact_destination start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  let st:=fst (snapshots (S j)) in
  GprCommit.destination st i =
    destination (source snapshots (S j) i) (RobFlags.exceptions st i) (CsrIrq.taken st).
Proof.
  intros L I st. unfold destination.
  rewrite <- (read _ _ _ _ _ Permit L I), <- (read _ _ _ _ _ Suppress L I),
    <- (read _ _ _ _ _ Address L I). reflexivity.
Qed.
End GprOrigin.

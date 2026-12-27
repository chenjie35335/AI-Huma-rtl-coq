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
From Huma Require Import HumaDutGprAddr HumaDutGprData HumaDutGprTrace
  HumaDutRdDecode HumaDutUpper HumaDutUJump HumaDutIrqPolicy HumaDutRead.
Module GprSplit.
Definition candidate x :=
  existsb (Z.eqb (x mod 128)) [3;19;23;51;55;103;111] ||
  existsb (Z.eqb (UJump.code x)) [4211;8307;12403;20595;24691;28787].
Definition classified r :=
  let e := RdPlan.key r in
  existsb (Z.eqb (NoWrite.lit e mod 128)) [3;19;23;51;55;103;111] ||
  match NoWrite.kind e with
  | NoWrite.Code => existsb (Z.eqb (NoWrite.lit e)) [4211;8307;12403;20595;24691;28787]
  | _ => false end.
Lemma classes : forallb classified RdPlan.rows = true.
Proof. vm_compute;reflexivity. Qed.
Lemma eligible x r : classified r = true ->
  RdDecode.matches_word x (RdPlan.key r) = true -> candidate x = true.
Proof.
  unfold classified,candidate. intros C E. rewrite (Upper.opcode _ _ E) in C.
  apply orb_true_iff in C as [C|C];[rewrite C;reflexivity|].
  unfold RdDecode.matches_word in E. apply Z.eqb_eq in E.
  destruct (NoWrite.kind (RdPlan.key r));try discriminate C.
  rewrite E in C. apply orb_true_iff. now right.
Qed.
Lemma no_match st x xs : forallb classified xs = true ->
  candidate x = false -> RdLookup.lookup st x xs = None.
Proof.
  induction xs as [|r xs IH];[reflexivity|]. intros V N.
  apply andb_true_iff in V as [C V]. cbn [RdLookup.lookup].
  destruct (RdDecode.matches_word x (RdPlan.key r)) eqn:E;[|exact (IH V N)].
  rewrite (eligible _ _ C E) in N. discriminate.
Qed.
Lemma zero st x : candidate x = false \/ bitSlice x 7 12 = 0 ->
  GprAddr.rd st x = 0.
Proof.
  intro N. unfold GprAddr.rd. destruct (ResultRd.trapped st);[reflexivity|].
  destruct (LoadDecode.accepted st);[|reflexivity].
  destruct N as [N|N].
  - unfold RdLookup.source. rewrite (no_match _ _ _ classes N). reflexivity.
  - rewrite N. destruct (RdLookup.source st x);reflexivity.
Qed.
Lemma fence x : x mod 128 = 15 -> candidate x = false.
Proof.
  intro O. unfold candidate. rewrite O.
  assert (N : forall y, y mod 128 = 115 -> (UJump.code x =? y) = false).
  { intros y Y. apply Z.eqb_neq. intro E.
    pose proof (UJump.low_code x) as T. rewrite E,Y,O in T. discriminate. }
  cbn [existsb]. rewrite !N by reflexivity. reflexivity.
Qed.
Lemma system x : x mod 128 = 115 -> bitSlice x 12 15 = 0 -> candidate x = false.
Proof.
  intros O F. unfold candidate,UJump.code. rewrite O. cbn [RdDecode.pattern]. rewrite F.
  assert (B : bitSlice x 0 7 = 115).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. exact O. }
  rewrite B. reflexivity.
Qed.

Definition needs (snapshots:nat->IFF) j i n :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  CsrIrq.taken prev = false ->
  if (n <=? 66)%nat then n<>62%nat -> n<>64%nat -> GprTrace.sources prev st i
  else if (n <=? 68)%nat then GprAddr.needs prev st i n
  else GprData.needs snapshots j i.

Theorem on_trace start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in
  (62<=n<=70)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> needs snapshots j i n) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st prev i N K.
  destruct (CsrIrq.taken prev) eqn:T.
  - exact (IrqPolicy.interrupt _ _ _ _ L T n (or_introl (or_intror (or_intror (or_intror N))))).
  - unfold needs in K. cbv zeta in K.
    destruct (n <=? 66)%nat eqn:B.
    + apply Nat.leb_le in B. refine (GprTrace.on_trace _ _ _ _ n L N _).
      intros E X Y _. split;[intros;exact (K E T X Y)|lia].
    + apply Nat.leb_gt in B. destruct (n <=? 68)%nat eqn:C.
      * apply Nat.leb_le in C. refine (GprAddr.on_trace _ _ _ _ L n ltac:(lia) _).
        intro E. exact (K E T).
      * apply Nat.leb_gt in C. refine (GprData.on_trace _ _ _ _ n L ltac:(lia) _).
        intro E. exact (K E T).
Qed.

Theorem no_write start env snapshots j n :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in let x := FetchLine.instruction prev i in
  (68<=n<=70)%nat ->
  (Priority.event (env j) (env (S j)) prev i -> CsrIrq.taken prev = false ->
    candidate x = false \/ bitSlice x 7 12 = 0) ->
  PhysicalEvent.passes st n.
Proof.
  intros L st prev i x N S. refine (on_trace _ _ _ _ n L ltac:(lia) _).
  intros E T. pose proof (zero st x (S E T)) as R.
  change (if (n <=? 66)%nat then n<>62%nat -> n<>64%nat -> GprTrace.sources prev st i
    else if (n <=? 68)%nat then GprAddr.needs prev st i n else GprData.needs snapshots j i).
  rewrite (proj2 (Nat.leb_gt n 66) ltac:(lia)). destruct (n <=? 68)%nat eqn:B.
  - apply Nat.leb_le in B. assert (n=68%nat) as -> by lia.
    change (GprAddr.rd st x <> 0 -> Dest.dest prev i mod 32 = GprAddr.rd st x).
    intro H. contradiction.
  - intro H. exfalso. exact (H R).
Qed.

End GprSplit.

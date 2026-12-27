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
From Huma Require Import HumaDutMatchWrite HumaDutMatchRead HumaDutMatchHistory
  HumaDutMatchOrigin HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux
  HumaDutMatchRoutes HumaDutMatchLatch HumaDutLoadCore HumaDutLoadDecode
  HumaDutChecker HumaDutPriority HumaDutStqWrite.
Import LoadLogic MatchWrite MatchDispatch MatchMux MatchRoutes.
Module MatchPath.
Definition headbank bs :=
  match bs with [] => 0 | b::_ => id (res b) end.
Definition route k := nth (k mod 8) banks [].
Lemma lookup k r :
  nth_error MatchHistory.rows k = Some r ->
  id (data r) = headbank (route k) /\ In (route k) banks.
Proof.
  intro E. assert (B : (k < 128)%nat).
  { change (k < List.length MatchHistory.rows)%nat.
    apply nth_error_Some. rewrite E. discriminate. }
  split.
  - assert (M : map (fun q => id (data q)) MatchHistory.rows =
                map (fun n => headbank (route n)) (seq 0 128)) by (vm_compute;reflexivity).
    pose proof (nth_error_map (fun q => id (data q)) k MatchHistory.rows) as N.
    rewrite E,M,nth_error_map,nth_error_seq in N by lia.
    rewrite (proj2 (Nat.ltb_lt _ _) B) in N. now inversion N.
  - unfold route. apply nth_In. change (k mod 8 < 8)%nat. now apply Nat.mod_upper_bound.
Qed.
Local Opaque MatchHistory.rows.
Theorem packet_at_write start env snapshots j k r :
  DutTrace.legal start env snapshots (S j) ->
  nth_error MatchHistory.rows k = Some r ->
  let now := fst (snapshots (S j)) in let before := fst (snapshots j) in
  view (word now (id (data r))) =
  match chosen now (route k) with
  | Some lane => MatchLatch.packet (word before (MatchLatch.source lane))
  | None => (0,0,0)
  end.
Proof.
  intros L R now before. destruct (lookup _ _ R) as [A I].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
  rewrite A. destruct (route k) as [|b tail];[discriminate P|].
  cbn [headbank]. rewrite (MatchMux.read d now H b tail V P).
  destruct (chosen now (b::tail)) as [lane|] eqn:E; [|reflexivity].
  apply (MatchLatch.latch _ _ _ _ _ L).
  pose proof (MatchMux.selected now _ _ E) as T. rewrite P in T.
  now apply in_rev.
Qed.

Lemma write_word r st : MatchWrite.certified r ->
  pick st 32 (payload r) = fst (fst (view (word st (id (data r))))).
Proof. intros _. reflexivity. Qed.
Lemma earlier start env snapshots j k :
  DutTrace.legal start env snapshots j -> (k<=j)%nat -> DutTrace.legal start env snapshots k.
Proof.
  intros (m & ins & outs & rs & M & D & O1 & R1 & I & Q & A) B.
  exists m,ins,outs,rs. refine (conj M (conj D (conj O1 (conj R1 (conj I (conj Q _)))))).
  intros n N. apply A. lia.
Qed.
Definition provenance (snapshots:nat->IFF) j i :=
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let k := Z.to_nat (MatchRead.robid prev i) in
  (flag st 206619 = true \/ LoadDecode.accepted st = true) ->
  exists r newer l older,
    nth_error MatchHistory.rows k = Some r /\
    (S l < j)%nat /\
    let e := fst (snapshots (S l)) in
    MatchHistory.history snapshots j = (newer ++ e :: older)%list /\
    Forall (fun c => MatchHistory.port r c = None) newer /\
    flag e PhysicalGuard.running = true /\ flag e (id (enable r)) = true /\
    match chosen e (route k) with
    | Some lane => StqWrite.cut (word (fst (snapshots l)) (MatchLatch.source lane)) 180 32 =
        FetchLine.instruction prev i
    | None => 0 = FetchLine.instruction prev i
    end.
Theorem matching start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  let i := Slots.slot (env (S j)) in
  Priority.event (env j) (env (S j)) prev i ->
  provenance snapshots j i -> PhysicalChecker.matching prev st i.
Proof.
  intros L prev st i A O. apply (MatchOrigin.matching _ _ _ _ L A).
  intro B. destruct (O B) as (r & newer & l & older & R & K & D & Y & Z0 & F & T).
  exists r,newer,(fst (snapshots (S l))),older.
  refine (conj R (conj D (conj Y (conj Z0 (conj F _))))).
  rewrite (write_word _ _ (proj1 (Forall_forall _ _) MatchHistory.checked _ (nth_error_In _ _ R))).
  rewrite (packet_at_write _ _ _ _ _ _ (earlier _ _ _ _ (S l) L ltac:(lia)) R).
  destruct (chosen (fst (snapshots (S l))) (route (Z.to_nat (MatchRead.robid (fst (snapshots j)) i))));
    exact T.
Qed.
End MatchPath.

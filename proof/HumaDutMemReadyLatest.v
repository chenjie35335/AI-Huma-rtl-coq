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
From Huma Require Import HumaDutExLoadMux HumaDutExLoadMaskCore HumaDutExLoadAudit HumaDutExLoadUpdate
  HumaDutExLoadSteps HumaDutExLoadOrder HumaDutExLoadRob HumaDutExLoadFields
  HumaDutExLoadRetire HumaDutExLoadFlops HumaDutExLoadTimeline HumaDutStqPack HumaDutStqWrite.
From Huma Require Import HumaDutMemReadyLatches HumaDutMemReadyLoad HumaDutMemReadyFields HumaDutMemReadyUpdate HumaDutExLoadLatest HumaDutExLoadLast.
Module MemReadyLatest.
Import ExLoadLatest.
Import ExLoadSteps ExLoadOrder ExLoadAudit MemReadyUpdate StqWrite ExLoadTimeline.
Local Opaque ExLoadRob.array stages operations.
Definition event st q o :=
  if reset st then Some 0 else option_map (fun p => write st p o) (latest st q stages operations).
Definition boot (snapshots:nat->IFF) q o w :=
  cut (ExLoadRob.item (fst (snapshots O)) q) o w.
Fixpoint replay (snapshots:nat->IFF) q o w j :=
  match j with
  | O => boot snapshots q o w
  | S k => match event (fst (snapshots k)) q o with
    | Some x => x
    | None => replay snapshots q o w k end
  end.
Definition read snapshots j i o w :=
  replay snapshots (ExLoadRetire.robno (fst (snapshots j)) i) o w j.
Lemma select d st q o w xs ps :
  observed d st -> routed d st -> clear st = false ->
  0<=q<128 -> MemReadyFields.supported o w -> wired xs -> audit xs ps ->
  cut (recover st xs) (offset q o) w =
    match latest st q xs ps with
    | Some p => write st p o
    | None => cut (ExLoadRob.item st q) o w end.
Proof.
  intros H U C Q V. revert ps. induction xs as [|x xs IH];intros [|p ps] W A;try contradiction.
  - apply ExLoadTimeline.packed;unfold MemReadyFields.supported in V;lia.
  - destruct W as [R W]. destruct A as [D A].
    pose proof (updated _ _ H _ _ _ _ q o w D (history _ _ H U _ W C) Q V) as T.
    specialize (IH _ W A). cbn [latest]. unfold recover at 1. cbn [newest].
    destruct (flag st (id (trigger x)));[|exact IH].
    rewrite T. cbn [andb]. destruct (ExLoadMask.target st (selector p) =? q);[reflexivity|exact IH].
Qed.
Lemma step startState env snapshots j q o w :
  DutTrace.legal startState env snapshots j -> 0<=q<128 -> MemReadyFields.supported o w ->
  let st := fst (snapshots j) in
  cut (word st (id ExLoadFlops.image)) (offset q o) w =
    match event st q o with Some x => x | None => cut (ExLoadRob.item st q) o w end.
Proof.
  intros L Q V st. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
  unfold st. rewrite (ExLoadOrder.on_trace _ _ _ _ L).
  unfold event,ExLoadSteps.last. rewrite <- (cleared _ _ _ _ L). fold st.
  destruct (clear st) eqn:C;[exact (zero _ _ _ Q V)|].
  pose proof (select d st _ _ _ _ _ H U C Q V connected checked) as T.
  unfold recover in T. rewrite T. destruct (latest st q stages operations);reflexivity.
Qed.

Lemma tracks startState env snapshots j q a o :
  DutTrace.legal startState env snapshots j ->
  0<=q<128 -> MemReadyFields.supported o 1 -> ExLoadRob.field_at q o a 1=true ->
  ExLoadFlops.latch (StqPack.bank 848) q a o 1 ->
  MemReadyLoad.recorded (fst (snapshots j)) q a = replay snapshots q o 1 j.
Proof.
  induction j as [|j IH];intros L Q V F X.
  assert (O:0<=o<104) by (unfold MemReadyFields.supported in V;lia).
  - cbn [replay]. unfold boot,StqWrite.cut.
    exact (eq_sym (ExLoadRob.field_value _ _ _ _ _ 1 Q F ltac:(lia) ltac:(lia))).
  - assert (O:0<=o<104) by (unfold MemReadyFields.supported in V;lia).
    pose proof (DutEdge.previous _ _ _ _ L) as P.
    unfold MemReadyLoad.recorded. rewrite <- (ExLoadRob.field_value _ _ _ _ _ 1 Q F ltac:(lia) ltac:(lia)).
    change (cut (ExLoadRob.item (fst (snapshots (S j))) q) o 1 = replay snapshots q o 1 (S j)).
    rewrite (ExLoadFlops.projected _ _ _ _ q a o 1 L Q ltac:(lia) ltac:(lia) ltac:(lia) F X).
    fold (MemReadyUpdate.offset q o). rewrite (step _ _ _ _ _ _ _ P Q V). cbn [replay].
    destruct (event (fst (snapshots j)) q o);[reflexivity|].
    unfold cut. rewrite (ExLoadRob.field_value _ _ _ _ _ 1 Q F ltac:(lia) ltac:(lia)).
    exact (IH P Q V F X).
Qed.
Import ExLoadLast.
Lemma event_hit st q o b : issued st q b ->
  event st q o = Some (MemReadyFields.write st b o).
Proof.
  intros [R [p [X Y]]]. unfold event. fold (winner st q). rewrite R,X.
  cbn [option_map]. unfold MemReadyUpdate.write. now rewrite Y.
Qed.
Lemma event_idle st q o : unchanged st q -> event st q o = None.
Proof. intros [R X]. unfold event. fold (winner st q). now rewrite R,X. Qed.
Lemma exact_value snapshots j q k b o w :
  final snapshots j q k b ->
  replay snapshots q o w j = MemReadyFields.write (fst (snapshots k)) b o.
Proof.
  induction j as [|j IH];intros (B & I & N);[lia|].
  cbn [replay]. destruct (Nat.eq_dec j k) as [->|D].
  - now rewrite (event_hit _ _ o _ I).
  - rewrite (event_idle _ _ o (N j ltac:(lia))). apply IH.
    split;[lia|]. split;[exact I|intros n T;apply N;lia].
Qed.
Lemma exists_write startState env snapshots j q :
  DutTrace.legal startState env snapshots j -> (0<j)%nat ->
  replay snapshots q 103 1 j <> 0 ->
  exists k b, final snapshots j q k b.
Proof.
  induction j as [|j IH];intros L J N;[lia|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  cbn [replay] in N. unfold event in N.
  destruct (reset (fst (snapshots j))) eqn:R;[contradiction|].
  fold (winner (fst (snapshots j)) q) in N.
  destruct (winner (fst (snapshots j)) q) as [p|] eqn:W.
  - cbn [option_map] in N. unfold MemReadyUpdate.write in N.
    destruct (act p) as [c|b] eqn:T;[contradiction|].
    exists j,b. split;[lia|]. split;[split;[exact R|exists p;auto]|intros;lia].
  - assert (D:(0<j)%nat) by (destruct j;[rewrite (reset_zero _ _ _ P) in R;discriminate|lia]).
    destruct (IH P D N) as (k & b & A & I & F).
    exists k,b. split;[lia|]. split;[exact I|]. intros n B.
    destruct (Nat.eq_dec n j) as [->|E];[split;assumption|apply F;lia].
Qed.
End MemReadyLatest.

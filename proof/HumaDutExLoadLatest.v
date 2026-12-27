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
Module ExLoadLatest.
Import ExLoadSteps ExLoadOrder ExLoadAudit ExLoadUpdate StqWrite ExLoadTimeline.
Local Opaque ExLoadRob.array stages operations.
Fixpoint latest st q xs ps :=
  match xs,ps with
  | x::xt,p::pt =>
    if flag st (id (trigger x)) && (ExLoadMask.target st (selector p) =? q)
    then Some p else latest st q xt pt
  | _,_ => None end.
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
  0<=q<128 -> supported o w -> wired xs -> audit xs ps ->
  cut (recover st xs) (offset q o) w =
    match latest st q xs ps with
    | Some p => write st p o
    | None => cut (ExLoadRob.item st q) o w end.
Proof.
  intros H U C Q V. revert ps. induction xs as [|x xs IH];intros [|p ps] W A;try contradiction.
  - apply ExLoadTimeline.packed;unfold supported in V;lia.
  - destruct W as [R W]. destruct A as [D A].
    pose proof (updated _ _ H _ _ _ _ q o w D (history _ _ H U _ W C) Q V) as T.
    specialize (IH _ W A). cbn [latest]. unfold recover at 1. cbn [newest].
    destruct (flag st (id (trigger x)));[|exact IH].
    rewrite T. cbn [andb]. destruct (ExLoadMask.target st (selector p) =? q);[reflexivity|exact IH].
Qed.
Lemma step startState env snapshots j q o w :
  DutTrace.legal startState env snapshots j -> 0<=q<128 -> supported o w ->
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
Lemma tracks startState env snapshots j q o w :
  DutTrace.legal startState env snapshots j -> 0<=q<128 -> supported o w ->
  ExLoadFields.field snapshots j q o w = replay snapshots q o w j.
Proof.
  induction j as [|j IH];intros L Q V;[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  change (cut (word (fst (snapshots j)) (id ExLoadFlops.image)) (offset q o) w = replay snapshots q o w (S j)).
  rewrite (step _ _ _ _ _ _ _ P Q V). cbn [replay].
  destruct (event (fst (snapshots j)) q o);[reflexivity|].
  rewrite (ExLoadFields.projected _ _ _ _ _ _ _ P Q V). exact (IH P Q V).
Qed.
Theorem on_trace startState env snapshots j i o w :
  DutTrace.legal startState env snapshots j -> (i<8)%nat -> supported o w ->
  ExLoadFields.read snapshots j i o w = read snapshots j i o w.
Proof.
  intros L I V. exact (tracks _ _ _ _ _ _ _ L (proj1 (ExLoadRetire.on_trace _ _ _ _ _ L I)) V).
Qed.
End ExLoadLatest.

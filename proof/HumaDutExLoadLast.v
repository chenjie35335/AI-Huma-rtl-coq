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
From Huma Require Import HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadUpdate HumaDutExLoadTimeline HumaDutExLoadLatest
  HumaDutExLoadValue HumaDutExLoadFields HumaDutExLoadRetire HumaDutLoadHistory.
Module ExLoadLast.
Import ExLoadSteps ExLoadOrder ExLoadAudit ExLoadTimeline ExLoadLatest.
Local Opaque operations stages.
Definition winner st q := latest st q stages operations.
Definition issued st q b := reset st = false /\
  exists p, winner st q = Some p /\ act p = Write b.
Definition unchanged st q := reset st = false /\ winner st q = None.
Definition final (snapshots:nat->IFF) j q k b :=
  (k<j)%nat /\ issued (fst (snapshots k)) q b /\
  forall n, (k<n<j)%nat -> unchanged (fst (snapshots n)) q.
Lemma reset_zero startState env snapshots :
  DutTrace.legal startState env snapshots O -> reset (fst (snapshots O)) = true.
Proof.
  intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [P _]]].
  destruct L as (m & ins & outs & rows & M & I & O1 & R & S & [_ T] & _).
  pose proof (proj2 (Retire.reset_path _ _ false H (eq_trans (P _ _ _ Retire.reset_row) T))) as F.
  unfold reset,flag,word. rewrite F. reflexivity.
Qed.
Lemma event_hit st q o b : issued st q b ->
  ExLoadLatest.event st q o = Some (ExLoadValue.write st b o).
Proof.
  intros [R [p [X Y]]]. unfold ExLoadLatest.event. fold (winner st q). rewrite R,X.
  cbn [option_map]. unfold ExLoadUpdate.write. now rewrite Y.
Qed.
Lemma event_idle st q o : unchanged st q -> ExLoadLatest.event st q o = None.
Proof. intros [R X]. unfold ExLoadLatest.event. fold (winner st q). now rewrite R,X. Qed.
Lemma exact_value snapshots j q k b o w :
  final snapshots j q k b ->
  ExLoadLatest.replay snapshots q o w j = ExLoadValue.write (fst (snapshots k)) b o.
Proof.
  induction j as [|j IH];intros (B & I & N);[lia|].
  cbn [ExLoadLatest.replay]. destruct (Nat.eq_dec j k) as [->|D].
  - now rewrite (event_hit _ _ o _ I).
  - rewrite (event_idle _ _ o (N j ltac:(lia))). apply IH.
    split;[lia|]. split;[exact I|intros n T;apply N;lia].
Qed.
Lemma exists_write startState env snapshots j q :
  DutTrace.legal startState env snapshots j -> (0<j)%nat ->
  ExLoadLatest.replay snapshots q 0 6 j <> 0 ->
  exists k b, final snapshots j q k b.
Proof.
  induction j as [|j IH];intros L J N;[lia|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  cbn [ExLoadLatest.replay] in N. unfold ExLoadLatest.event in N.
  destruct (reset (fst (snapshots j))) eqn:R;[contradiction|].
  fold (winner (fst (snapshots j)) q) in N.
  destruct (winner (fst (snapshots j)) q) as [p|] eqn:W.
  - cbn [option_map] in N. unfold ExLoadUpdate.write in N.
    destruct (act p) as [c|b] eqn:T;[contradiction|].
    exists j,b. split;[lia|]. split;[split;[exact R|exists p;auto]|intros;lia].
  - assert (D:(0<j)%nat) by (destruct j;[rewrite (reset_zero _ _ _ P) in R;discriminate|lia]).
    destruct (IH P D N) as (k & b & A & I & F).
    exists k,b. split;[lia|]. split;[exact I|]. intros n B.
    destruct (Nat.eq_dec n j) as [->|E];[split;assumption|apply F;lia].
Qed.
Lemma bits_nonzero op : LoadHistory.loads op = true -> LoadHistory.bits op <> 0.
Proof.
  unfold LoadHistory.loads,LoadHistory.bits.
  destruct (20483=?op),(16387=?op),(8195=?op),(4099=?op),(3=?op);discriminate.
Qed.
Theorem payload startState env snapshots j i pa op :
  DutTrace.legal startState env snapshots j -> (0<j)%nat -> (i<8)%nat ->
  LoadHistory.loads op = true ->
  let q := ExLoadRetire.robno (fst (snapshots j)) i in
  (ExLoadFields.read snapshots j i 38 32 = pa /\
   ExLoadFields.read snapshots j i 0 6 = LoadHistory.bits op <->
   exists k b, final snapshots j q k b /\
     ExLoadValue.write (fst (snapshots k)) b 38 = pa /\
     ExLoadValue.write (fst (snapshots k)) b 0 = LoadHistory.bits op).
Proof.
  intros L J I A q.
  rewrite (ExLoadLatest.on_trace _ _ _ _ _ 38 32 L I ltac:(unfold supported;auto)),
    (ExLoadLatest.on_trace _ _ _ _ _ 0 6 L I ltac:(unfold supported;auto)).
  unfold ExLoadLatest.read. fold q. split.
  - intros [P W]. destruct (exists_write _ _ _ _ q L J ltac:(rewrite W;exact (bits_nonzero _ A)))
      as [k [b F]]. exists k,b. split;[exact F|].
    rewrite <- (exact_value _ _ _ _ _ 38 32 F),<- (exact_value _ _ _ _ _ 0 6 F). auto.
  - intros [k [b [F T]]]. rewrite (exact_value _ _ _ _ _ 38 32 F),(exact_value _ _ _ _ _ 0 6 F). exact T.
Qed.
End ExLoadLast.

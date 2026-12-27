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
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
From Huma Require Import HumaDutContNextGate.
Import ContGate.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead HumaDutStqArray
  HumaDutSqWbd HumaDutSqPrefix HumaDutExLoadRob HumaDutExLoadRetire.
Import Stq.
From Huma Require Import HumaDutMemReady.
Import MemReady.
From Huma Require Import HumaDutMemReadyLoad HumaDutExLoadFlops HumaDutExLoadTimeline
  HumaDutExLoadOrder HumaDutExLoadSteps HumaDutStqPack HumaDutStqWrite.
From Huma Require Import HumaDutMemReadyLatches HumaDutSqNextPermit HumaDutContNextHistory.
Module MemReadyHistory.
Import ExLoadFlops ExLoadRob ExLoadTimeline.
Local Opaque ExLoadRob.array ExLoadOrder.stages.
Lemma reconstruct startState env snapshots j q a o :
  DutTrace.legal startState env snapshots j ->
  0<=q<128 -> 0<=o<104 -> field_at q o a 1=true ->
  latch (StqPack.bank 848) q a o 1 ->
  MemReadyLoad.recorded (fst (snapshots j)) q a = replay snapshots q o 1 j.
Proof.
  induction j as [|j IH];intros L Q O F X.
  - cbn [replay]. unfold StqWrite.cut.
    exact (eq_sym (field_value _ _ _ _ _ 1 Q F ltac:(lia) ltac:(lia))).
  - pose proof (DutEdge.previous _ _ _ _ L) as P.
    unfold MemReadyLoad.recorded. rewrite <- (field_value _ _ _ _ _ 1 Q F ltac:(lia) ltac:(lia)).
    change (StqWrite.cut (item (fst (snapshots (S j))) q) o 1 = replay snapshots q o 1 (S j)).
    rewrite (ExLoadFlops.projected _ _ _ _ q a o 1 L Q ltac:(lia) ltac:(lia) ltac:(lia) F X).
    rewrite (ExLoadOrder.on_trace _ _ _ _ P). unfold ExLoadSteps.last.
    rewrite (cleared _ _ _ _ P). fold (event (fst (snapshots j))). cbn [replay].
    destruct (event (fst (snapshots j)));[reflexivity|].
    rewrite (packed _ q o 1 Q ltac:(lia) ltac:(lia) ltac:(lia)).
    unfold StqWrite.cut. rewrite (field_value _ _ _ _ _ 1 Q F ltac:(lia) ltac:(lia)).
    exact (IH P Q O F X).
Qed.
Definition writes (s:nat->IFF) k j x :=
  (k<j)%nat /\ event (fst (s k))=Some x /\
  forall t, (k<t<j)%nat -> event (fst (s t))=None.
Definition tag q x z :=
  StqWrite.cut x (start q+103) 1=1 /\ StqWrite.cut x (start q+102) 1=z.
Definition source (s:nat->IFF) j i :=
  let st:=fst (s j) in let q:=ExLoadRetire.robno st i in
  exists k x, writes s k j x /\ tag q x (rob_flag st i).
Lemma latest s k j x q o : writes s k j x ->
  replay s q o 1 j = StqWrite.cut x (start q+o) 1.
Proof.
  induction j as [|j IH];intros [B [E N]];[lia|].
  cbn [replay]. destruct (Nat.eq_dec k j) as [->|D].
  - now rewrite E.
  - rewrite (N j ltac:(lia)). apply IH. split;[lia|]. split;[exact E|].
    intros t T. apply N. lia.
Qed.
Lemma exists_latest startState env s j : DutTrace.legal startState env s j ->
  j<>O -> exists k x, writes s k j x.
Proof.
  induction j as [|j IH];intros L D;[congruence|].
  destruct (event (fst (s j))) as [x|] eqn:E.
  - exists j,x. split;[lia|]. split;[exact E|]. intros t T. lia.
  - pose proof (DutEdge.previous _ _ _ _ L) as P.
    assert (J:j<>O).
    { intros ->. unfold event,reset in E. rewrite (SqNextPermit.initial_reset _ _ _ P) in E. discriminate. }
    destruct (IH P J) as [k [x [B [A N]]]]. exists k,x.
    split;[lia|]. split;[exact A|]. intros t T.
    destruct (Nat.eq_dec t j) as [->|V];[exact E|]. apply N. lia.
Qed.
Theorem from_history startState env s j i :
  DutTrace.legal startState env s j -> (i<8)%nat ->
  let st:=fst (s j) in rst st=true ->
  (MemReadyLoad.ready st i <-> source s j i).
Proof.
  intros L I st R. assert (D:j<>O).
  { intro X. subst j. unfold st in R. now rewrite (ContHistory.reset_initial _ _ _ L) in R. }
  destruct (ExLoadRetire.on_trace _ _ _ _ _ L I) as [Q _]. fold st in Q.
  pose proof (ExLoadRob.fields _ Q) as T. unfold layout in T.
  rewrite !andb_true_iff in T. destruct T as [[_ A] B].
  destruct (MemReadyLatches.certified _ Q) as [P V].
  unfold MemReadyLoad.ready,source. fold st.
  pose proof (reconstruct _ _ _ _ _ _ 103 L Q ltac:(lia) B P) as G.
  pose proof (reconstruct _ _ _ _ _ _ 102 L Q ltac:(lia) A V) as F.
  fold st in G,F. rewrite G,F.
  split.
  - intro J. destruct (exists_latest _ _ _ _ L D) as [k [x W]].
    exists k,x. split;[exact W|]. now rewrite (latest _ _ _ _ _ _ W),(latest _ _ _ _ _ _ W) in J.
  - intros [k [x [W Z]]]. rewrite (latest _ _ _ _ _ _ W),(latest _ _ _ _ _ _ W). exact Z.
Qed.
Theorem on_trace startState env s j i :
  DutTrace.legal startState env s j -> (i<8)%nat ->
  let st:=fst (s j) in
  DutTrace.guarded st (MemReady.port (MemReadyLoad.pos i)) <->
  (rst st=true -> LdEnable.valid st i=true -> source s j i).
Proof.
  intros L I st. unfold st. rewrite (MemReadyLoad.on_trace _ _ _ _ _ L I).
  split;intros X R V;[apply (proj1 (from_history _ _ _ _ _ L I R))|
    apply (proj2 (from_history _ _ _ _ _ L I R))];exact (X R V).
Qed.
End MemReadyHistory.

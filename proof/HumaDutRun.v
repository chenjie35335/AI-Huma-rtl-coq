From Coq Require Import List ZArith Bool Lia PrimString Permutation.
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
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInitialBoot HumaDutInitialOrder
 HumaDutDivChecks HumaDutDivTotal HumaDutInputState HumaDutEdge HumaDutFrame.
From Huma Require Import HumaDutInitialPass HumaDutEdgeState.
From Huma Require Import HumaDutInitialLegal HumaDutCycle HumaDutInputDistinct HumaDutRetire.
Module DutRun.
Import DutInitial DutCycle.
Definition preserved m ins outs rows := forall start env snapshots j,
 DutTrace.prefix m ins outs rows start env snapshots j ->
 Forall (DutTrace.defined (DutTrace.state_at rows start snapshots j)) (DutTrace.regs rows) ->
 Forall (DutTrace.defined (DutTrace.state_at rows start snapshots (S j))) (DutTrace.regs rows).
Section Model.
Variables (m:@VModuleDecl Z) (ins outs rows:list RV.equation).
Hypothesis R:ready m ins outs rows.
Variables (start:State) (env:nat->State).
Fixpoint registers n : State :=
 match n with
 | O=>restrict (DutTrace.regs rows) start
 | S j=>let r:=registers j in
   restrict (DutTrace.regs rows) (hupds r (snd (sample m ins (env j) r)))
 end.
Definition snapshots j:=sample m ins (env j) (registers j).
Lemma simulation n : DutTrace.state_at rows start snapshots n=registers n.
Proof.
 induction n as [|j IH];[reflexivity|]. cbn [DutTrace.state_at]. rewrite IH. reflexivity.
Qed.
Lemma filtered n : restrict (DutTrace.regs rows) (registers n)=registers n.
Proof. destruct n;apply idem. Qed.
Lemma point j :
 Forall (DutTrace.defined (env j)) ins ->
 Forall (DutTrace.defined (registers j)) (DutTrace.regs rows) ->
 DutTrace.sample m ins outs rows start env snapshots j.
Proof.
 intros Input FF. split;[exact Input|]. split;[|constructor].
 rewrite simulation. exact (cycle _ _ _ _ _ _ R Input FF (filtered j)).
Qed.
Hypotheses (Init:Forall (DutTrace.defined start) (DutTrace.regs rows))
 (Reset:DutTrace.signal (env O) reset_n_id 1 0).
Lemma first : Forall (DutTrace.defined (registers O)) (DutTrace.regs rows).
Proof.
 apply Forall_forall. intros e E. apply (InitialLegal.transport start _ _ (proj1 (Forall_forall _ _) Init e E)).
 cbn [registers restrict hfind hmove]. unfold restrict.
 rewrite (InputState.filtered_lookup _ _ _ (in_map RV.lhs _ _ E)). reflexivity.
Qed.
Theorem finite k :
 (forall j,(j<=k)%nat -> Forall (DutTrace.defined (env j)) ins) ->
 (forall j,(j<k)%nat -> DutTrace.prefix m ins outs rows start env snapshots j ->
   Forall (DutTrace.defined (registers j)) (DutTrace.regs rows) ->
   Forall (DutTrace.defined (registers (S j))) (DutTrace.regs rows)) ->
 DutTrace.prefix m ins outs rows start env snapshots k /\
 Forall (DutTrace.defined (registers k)) (DutTrace.regs rows).
Proof.
 intros Input Step. induction k as [|k IH].
 - split;[|exact first]. refine (conj Init (conj Reset _)).
   intros j J. assert (j=O) as -> by lia. exact (point O (Input _ J) first).
 - destruct (IH (fun j J=>Input j ltac:(lia)) (fun j J=>Step j ltac:(lia))) as [P D].
   pose proof (Step k ltac:(lia) P D) as Next.
   split;[|exact Next]. refine (conj Init (conj Reset _)).
   intros j J. destruct (Nat.eq_dec j (S k)) as [->|N].
   + exact (point _ (Input _ J) Next).
   + exact (proj2 (proj2 P) j ltac:(lia)).
Qed.
Theorem run k :
 preserved m ins outs rows ->
 (forall j,(j<=k)%nat -> Forall (DutTrace.defined (env j)) ins) ->
 DutTrace.legal start env snapshots k.
Proof.
 intros Step V. destruct R as (M & I & O1 & D & _).
 exists m,ins,outs,rows. refine (conj M (conj I (conj O1 (conj D _)))).
 refine (proj1 (finite k V _)).
 intros j J P A. rewrite <-simulation in A |- *. exact (Step _ _ _ _ P A).
Qed.
End Model.
Definition release ins : State :=
 hmergeR (seed ins) (HMapStr [(reset_n_id,Frame.bits 1 1)]).
Definition pulse ins (j:nat) := match j with O=>seed ins|S _=>release ins end.
Lemma reset_high ins : DutTrace.signal (release ins) reset_n_id 1 1.
Proof.
 split;[change (0<=1<2);lia|]. unfold release,sfind.
 rewrite hmergeR_hfind by exact Logic.I. reflexivity.
Qed.
Lemma unique_key xs e e' : NoDup (map RV.lhs xs) ->
 In e xs -> In e' xs -> RV.lhs e=RV.lhs e' -> e=e'.
Proof.
 induction xs as [|a xs IH];[contradiction|].
 intros D E F K. inversion D as [|? ? N T];subst.
 destruct E as [->|E],F as [H|F];[congruence| | |now apply IH].
 - exfalso. apply N. rewrite K. now apply in_map.
 - subst a. exfalso. apply N. rewrite <- K. now apply in_map.
Qed.
Lemma inputs_ready m ins outs rows : ready m ins outs rows ->
 forall j,Forall (DutTrace.defined (pulse ins j)) ins.
Proof.
 intros (_ & I & O1 & _ & _ & D & _) [|j];[exact D|].
 pose proof (nodup_left _ _ (io_unique _ _ I O1)) as N.
 pose proof (NS.row_in _ _ _ _ _ I Retire.reset_row) as Z.
 apply Forall_forall. intros e E. destruct (Z.eq_dec (RV.lhs e) reset_n_id) as [K|K].
 - rewrite (unique_key _ _ _ N E Z K).
   exists 1. exact (reset_high ins).
 - apply (InitialLegal.transport _ _ _ (proj1 (Forall_forall _ _) D _ E)).
   cbn [pulse]. unfold release. rewrite hmergeR_hfind by exact Logic.I.
   cbn [hfind hmove haccessO haccessV].
   destruct (vid_eqb _ _) eqn:B;[apply vid_eqb_eq in B;congruence|reflexivity].
Qed.
Definition advances := forall m ins outs rows,ready m ins outs rows -> preserved m ins outs rows.
Theorem all_prefixes : advances ->
 forall m ins outs rows,ready m ins outs rows ->
 forall start env,Forall (DutTrace.defined start) (DutTrace.regs rows) ->
 DutTrace.signal (env O) reset_n_id 1 0 ->
 exists trace,forall k,(forall j,(j<=k)%nat -> Forall (DutTrace.defined (env j)) ins) ->
 DutTrace.legal start env trace k.
Proof.
 intros A m ins outs rows R start env Init Reset.
 exists (snapshots m ins rows start env).
 intros k V. exact (run _ _ _ _ R _ _ Init Reset k (A _ _ _ _ R) V).
Qed.
Theorem pulse_trace : advances ->
 exists start env trace,
 DutTrace.signal (env O) reset_n_id 1 0 /\
 (forall j,DutTrace.signal (env (S j)) reset_n_id 1 1) /\
 forall k,DutTrace.legal start env trace k.
Proof.
 intro A. destruct initialized as (m & ins & outs & rows & R).
 pose proof R as (_ & _ & _ & _ & Init & _ & Reset).
 destruct (all_prefixes A _ _ _ _ R _ (pulse ins) Init Reset) as [trace L].
 exists (seed (DutTrace.regs rows)),(pulse ins),trace.
 split;[exact Reset|]. split;[intro;apply reset_high|].
 intro k. apply L. intros j _. exact (inputs_ready _ _ _ _ R j).
Qed.
End DutRun.

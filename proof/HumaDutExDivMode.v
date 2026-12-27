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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.
From Huma Require Import HumaDutStqWrite HumaDutExDivStep.
From Huma Require Import HumaDutExDivZero.
From Huma Require Import HumaDutExDivShape.
From Huma Require Import HumaDutExDivSound HumaDutExDivRows HumaDutExDivTrace
 HumaDutExDivSign HumaDutExDivLoad HumaDutExDivTrans.
Module ExDivMode.
Import ExDivZero ExDivShape ExDivSound ExDivTrace ExDivTrans ExDivLoad ExDivSign.
Section Circuit.
Variables (d st after:State) (m:store) (rst:bool).
Hypotheses (C:consistent m) (H:observed d st) (U:DutEdge.updates d st after)
 (Reset:rd d st 2=value 1 (Z.b2z rst)).
Lemma sweep r f xs :
 (r=true -> rst=false) -> holds st f -> loop m r f xs=true -> holds st (fold_left seed xs f).
Proof.
 intros R. induction xs in f |- *;[intros;assumption|].
 intros F E. cbn [loop] in E. apply andb_true_iff in E as [A B].
 apply IHxs;[apply more;[exact F|]|exact B]. exact (sound _ _ _ _ _ C H U Reset _ _ _ _ _ F R A).
Qed.
Lemma flops ff f r g :
 (r=true -> rst=false) -> holds st f -> holds after g ->
 forallb (fun a=>ExDivShape.certified m f r true (fst a) (snd a)) ff=true -> holds after (fold_left seed ff g).
Proof.
 intros R F. induction ff in g |- *;[intros;assumption|].
 intros G E. cbn [forallb] in E. apply andb_true_iff in E as [A B].
 apply IHff;[apply more;[exact G|]|exact B]. exact (sound _ _ _ _ _ C H U Reset _ _ _ _ _ F R A).
Qed.
Lemma advance ff f r xs :
 (r=true -> rst=false) -> holds st f -> batch m ff f r xs=true -> holds after (fold_left seed ff blank).
Proof.
 intros R F E. unfold batch in E. apply andb_true_iff in E as [A B].
 exact (flops _ _ _ _ R (sweep _ _ _ R F A) (ExDivZero.start after) B).
Qed.
End Circuit.
Section Trace.
Variables (init:State) (env:nat->State) (snapshots:nat->IFF).
Lemma propagate d s t r f xs g :
 observed d s -> DutEdge.updates d s t -> rd d s 2=value 1 (Z.b2z r) ->
 ExDivRows.path f xs g -> holds s f -> holds s g.
Proof.
 intros H U R P. induction P as [m a ys C V|a b c ys zs _ IH _ J];intro F.
 - exact (sweep _ _ _ _ _ C H U R false _ _ ltac:(discriminate) F V).
 - exact (J (IH F)).
Qed.
Lemma output_spec m f : ExDivRows.outputs_ok m f = true ->
 forallb (fun a=>ExDivShape.certified m f false true (fst a) (snd a)) ExDivRows.ff=true.
Proof. exact (fun H=>H). Qed.
Lemma invariant j :
 ExDivRows.test -> DutTrace.legal init env snapshots (S j) ->
 holds (st snapshots (S j)) ExDivRows.state0.
Proof.
 intros (B & S0 & F & _).
 pose proof (prepared ExDivRows.locations) as C.
 induction j as [|j IH];intro L.
 - destruct (timing _ _ _ _ L) as (d & H & U & _ & Reset).
   assert (Z0:rst env O=false).
   { destruct L as (m0 & ins & outs & rows & M & I & O' & R' & _ & [_ Reset0] & _).
     unfold rst,flag,word. rewrite Reset0;reflexivity. }
   exact (advance _ _ _ _ _ C H U Reset _ _ _ _ (fun _=>Z0) (ExDivZero.start _) B).
 - destruct (timing _ _ _ _ L) as (d & H & U & _ & Reset).
   pose proof (propagate _ _ _ _ _ _ _ H U Reset S0 (IH (DutEdge.previous _ _ _ _ L))) as G.
   exact (flops _ _ _ _ _ C H U Reset _ _ false _ ltac:(discriminate) G (ExDivZero.start _) (output_spec _ _ F)).
Qed.
Lemma zero j :
 ExDivRows.test -> DutTrace.legal init env snapshots (S j) ->
 flag (st snapshots (S j)) 236718=false /\ flag (st snapshots (S j)) 236834=false.
Proof.
 intros T L. pose proof (invariant _ T L) as Z0.
 destruct T as (_ & _ & _ & A & B).
 unfold flag. split;apply Z.eqb_neq;intro E.
 - pose proof (Z0 _ _ A) as Q. rewrite E in Q;discriminate.
 - pose proof (Z0 _ _ B) as Q. rewrite E in Q;discriminate.
Qed.
Theorem full_width j : DutTrace.legal init env snapshots j ->
 only_rv32 env snapshots unit0 j /\ only_rv32 env snapshots unit1 j.
Proof.
 intro L.
 assert (W:forall n,(n<j)%nat -> rst env n=true ->
    flag (st snapshots n) 236718=false /\ flag (st snapshots n) 236834=false).
 { intros [|k] N E.
   - destruct L as (m0 & ins & outs & rows & M & I & O' & R' & _ & [_ Reset0] & _).
     unfold rst,flag,word in E. rewrite Reset0 in E;discriminate.
   - assert (P:DutTrace.legal init env snapshots (S k)).
     { destruct L as (m0 & ins & outs & rows & M & I & O' & R' & A & B & D).
       exists m0,ins,outs,rows. refine (conj M (conj I (conj O' (conj R' (conj A (conj B _)))))).
       intros;apply D;lia. }
     exact (zero _ ExDivRows.tested P). }
 split; intros n N E _;[exact (proj1 (W n N E))|exact (proj2 (W n N E))].
Qed.
End Trace.
End ExDivMode.

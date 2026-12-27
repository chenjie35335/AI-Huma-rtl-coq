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
Local Opaque inputs cells outputs declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus HumaDutFrame HumaDutLoadCore HumaDutCsrIrq
 HumaDutCsrReadonly HumaDutTrapNextReplay HumaDutTrapNext HumaDutRobFlags
 HumaDutRobDoneCursor HumaDutRobDonePhysical HumaDutTrapPriority HumaDutTrapCases
 HumaDutRetire HumaDutDest HumaDutCsrNormalPort.
Module TrapOrigin.
Import Bus LoadLogic TrapNextReplay.
(* Each option names an actual CSR write. The privilege component also
   names the mret that consumed the saved mode. *)
Definition move st (q:option (nat*nat)*option nat) k :=
 let pr:=fst q in let pp:=snd q in
 if flag st 2 then
   (if save_m st || save_s st then None
    else if ret_m st then option_map (fun w=>(w,k)) pp
    else if ret_s st then None else pr,
    if CsrReadonly.write st 0x300 then Some k
    else if CsrReadonly.write st 0x100 then pp
    else if save_m st then option_map (@fst nat nat) pr
    else if save_s st then pp
    else if ret_m st then None else pp)
 else (None,None).
Fixpoint source (s:nat->IFF) j :=
 match j with
 | O => (None,None)
 | S k => move (fst (s k)) (source s k) k
 end.
Definition bad (s:nat->IFF) w := reserved (CsrNormalPort.result (fst (s w))).
Definition test s (x:option nat) :=
 match x with None=>false | Some k=>bad s k end.
Lemma exact_source start env s j : DutTrace.legal start env s j ->
 let p:=source s j in
 replay s j=(test s (option_map (@fst nat nat) (fst p)),test s (snd p)).
Proof.
 induction j as [|j IH];intro L;[reflexivity|].
 pose proof (HumaDutEdge.DutEdge.previous _ _ _ _ L) as P.
 cbn [source replay]. rewrite (IH P). unfold move,advance.
 destruct (source s j) as [a b]. cbn [fst snd].
 destruct (flag _ _);[|reflexivity]. f_equal.
 - destruct (_ || _);[reflexivity|]. destruct (ret_m _);[now destruct b|].
   now destruct (ret_s _).
 - destruct (CsrReadonly.write _ 0x300);[now rewrite (CsrNormalPort.edge _ _ _ _ P)|].
   destruct (CsrReadonly.write _ 0x100);[reflexivity|].
   destruct (save_m _);[reflexivity|]. destruct (save_s _);[reflexivity|].
   now destruct (ret_m _).
Qed.
Definition written (s:nat->IFF) w j :=
 (w<j)%nat /\ CsrReadonly.write (fst (s w)) 0x300=true /\
 forall u,(w<=u<j)%nat -> flag (fst (s u)) 2=true.
Lemma weaken s w j : written s w j -> flag (fst (s j)) 2=true -> written s w (S j).
Proof.
 intros [W [A R]] B. split;[lia|]. split;[exact A|].
 intros u U. destruct (Nat.eq_dec u j) as [->|N];[exact B|apply R;lia].
Qed.
Lemma provenance s j :
 (forall w r,fst (source s j)=Some (w,r) ->
    written s w j /\ (w<r<j)%nat /\ ret_m (fst (s r))=true) /\
 (forall w,snd (source s j)=Some w -> written s w j).
Proof.
 induction j as [|j [P Q]];[split;intros;discriminate|].
 cbn [source]. unfold move. destruct (flag _ _) eqn:B;[|split;intros;discriminate].
 cbn [fst snd]. split.
 - intros w r. destruct (_ || _);[discriminate|].
   destruct (ret_m _) eqn:M.
   + destruct (snd (source s j)) as [z|] eqn:E;[|discriminate].
     intros [= -> <-]. specialize (Q w eq_refl).
     split;[now apply weaken|]. split;[destruct Q;lia|exact M].
   + destruct (ret_s _);[discriminate|]. intro E.
     destruct (P w r E) as [W [H R]]. split;[now apply weaken|]. split;[lia|exact R].
 - intros w. destruct (CsrReadonly.write _ 0x300) eqn:E.
   + intros [= <-]. split;[lia|]. split;[exact E|]. intros u U. now replace u with j by lia.
   + intro T. apply weaken;[|exact B]. revert T.
     destruct (CsrReadonly.write _ 0x100);[apply Q|].
     destruct (save_m _).
     * destruct (fst (source s j)) as [[z r]|];[|discriminate].
       intros [= ->]. exact (proj1 (P w r eq_refl)).
     * destruct (save_s _);[apply Q|]. destruct (ret_m _);[discriminate|apply Q].
Qed.

Definition head st := RobPhysical.entry st (RobPhysical.index st 0).
Definition clear (s:nat->IFF) j :=
 let st:=fst (s j) in let x:=head st in
 let k:=bitSlice x 0 5 in
 (negb (CsrIrq.taken st) && flag st 89879 &&
   (((k =? 14) || (k =? 15)) &&
    (TrapCases.pf (bitSlice x 13 16) || (bitSlice x 12 13 =? 1)))) =false /\
 (negb (CsrIrq.taken st) && flag st 89879 && (k =? 9)=true ->
  forall w r,fst (source s j)=Some (w,r) ->
    written s w j -> (w<r<j)%nat -> ret_m (fst (s r))=true -> bad s w=false).
Lemma exact_bad start env s j b : DutTrace.legal start env s j ->
 (b && fst (replay s j)=false <->
  (b=true -> forall w r,fst (source s j)=Some (w,r) ->
    written s w j -> (w<r<j)%nat -> ret_m (fst (s r))=true -> bad s w=false)).
Proof.
 intro L. rewrite (exact_source _ _ _ _ L). cbn [fst].
 pose proof (proj1 (provenance s j)) as Q.
 destruct b;[|split;[intros _ E;discriminate|reflexivity]].
 destruct (fst (source s j)) as [[w r]|].
 - split.
   + intros E _ a t [= <- <-] _ _ _. exact E.
   + intro H. destruct (Q w r eq_refl) as [W [K R]]. exact (H eq_refl w r eq_refl W K R).
 - split;[intros _ _ a t E;discriminate|reflexivity].
Qed.
Theorem diagnostic start env s j :
 DutTrace.legal start env s j ->
 (DutTrace.guarded (fst (s j)) (nth 113 assert_ports (0,0)) <->
   (DutTrace.signal (env j) reset_n_id 1 1 -> clear s j)).
Proof.
 intro L. rewrite (TrapNextReplay.diagnostic _ _ _ _ L).
 destruct j as [|j].
 - destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
   split;intros _ A;discriminate (Retire.unique _ _ _ _ _ A R).
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (RobPhysical.read d _ O H (RobCursor.on_trace _ _ _ _ L) ltac:(lia)) as P.
   unfold clear,head. cbv zeta. rewrite <- P.
   unfold failure,TrapNext.xret_fault,TrapPriority.pages,TrapPriority.triple,
     RobFlags.kind,RobFlags.on,RobFlags.row,pick. cbn [offset key].
   rewrite orb_false_iff,(exact_bad _ _ _ _ _ L). reflexivity.
Qed.

End TrapOrigin.

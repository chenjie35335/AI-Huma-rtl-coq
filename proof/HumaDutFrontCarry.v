From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPc.
Import Bus.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutMatchFront HumaDutMatchF2BRead HumaDutMatchF2BEdge.
From Huma Require Import HumaDutMatchDecodeBus.
From Huma Require Import HumaDutFifoHistory.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.

From Huma Require Import HumaDutReadTree HumaDutResult HumaDutRobFlags.
From Huma Require Import HumaDutCacheFlush HumaDutCsrPathHeld HumaDutTrapNext HumaDutTrapLogic.
From Huma Require Import HumaDutFrontContext HumaDutFifoContext HumaDutNpcDeepLifeWindow.
Module FrontCarry.
Import FrontCount.
Import MatchDecodeBus MatchFront FrontContext.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Lemma advance j : DutTrace.legal init env s (S j) ->
 NpcDeepLifeWindow.running env s j -> context (cycle s (S j))=context (cycle s j).
Proof.
 intros L [A N]. destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e [G Z0]].
 unfold context,cycle. f_equal.
 - exact (CsrPathHeld.step _ _ _ _ CsrPathHeld.SATP L A N).
 - change (TrapLogic.mode (fst(s(S j)))=word (fst(s j)) 235493).
   rewrite (TrapNext.privilege_step _ _ _ _ L),(ReadRoute.bit_value _ _ _ _ Z0),A.
   exact (quiet _ _ G N).
Qed.
Lemma step j : DutTrace.legal init env s (S j) -> powered (env j)=true ->
 FrontCount.clear (cycle s (S j))=false -> context (cycle s (S j))=context (cycle s j).
Proof.
 intros L A B. change (flag (cycle s (S j)) 260323=false) in B.
 pose proof (CacheFlush.capture _ _ _ _ 260323 865 1264 331213 295 218 (node 158387) (fun st=>flag st 158387)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158387 288 204 ltac:(vm_compute;auto)))) as X.
 rewrite B,A in X.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e [G Z0]].
 pose proof (RobFlags.either e (fst(s j)) G (Result.P 158387 288 204) (node 89879) (node 236994) _ _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ G 89879 287 110 ltac:(vm_compute;auto))
     (tap_bit _ _ G 236994 849 1022 ltac:(vm_compute;auto))) as D.
 change (false=flag (fst(s j)) 158387) in X.
 pose proof (ReadRoute.bit_value _ _ _ _ D) as K. cbn [Result.id] in K. rewrite K in X.
 symmetry in X. apply orb_false_iff in X as [N _].
 exact (advance j L (conj A N)).
Qed.
Definition seen j q := clear (cycle s j)=false -> forall k,stored s j q=Sent k ->
 context (cycle s j)=context (cycle s k).
Theorem queue j : DutTrace.legal init env s (S j) ->
 let st:=cycle s (S j) in
 FifoHistory.valid 8 (seen (S j)) (read_ptr st) (write_ptr st) (size st).
Proof.
 refine (FifoContext.maintained 8 (DutTrace.legal init env s) seen
   (fun k=>read_ptr (cycle s k)) (fun k=>write_ptr (cycle s k)) (fun k=>size (cycle s k))
   (fun k=>powered (env k)) (fun k=>clear (cycle s k)) (fun k=>push (cycle s k))
   (fun k=>take (cycle s k)) ltac:(lia) (DutEdge.previous init env s)
   (MatchPipeEdge.begin_reset init env s O) _ _ (FrontCountEdge.transition init env s) j).
 - intros k L. destruct (Frame.at_edge _ _ _ _ L) as [d H]. split.
   + exact (proj1 (proj1 (PhysicalPc.get _ _ H 268327 4 871 1064 ltac:(vm_compute;auto)))).
   + unfold take. rewrite !andb_true_iff,!negb_true_iff,Z.eqb_neq. intros [[_ A] B]. auto.
 - intros a K L P q Prev C k W. rewrite (step a L P C).
   cbn [stored] in W. change (MatchF2BEdge.writes (cycle s a) q) with
     (push (cycle s a) && (q=?write_ptr (cycle s a))) in W.
   destruct (push _ && _) eqn:B;[now injection W as ->|].
   destruct Prev as [[D R]|[D ->]];[exact (R D k W)|].
   now rewrite D,Z.eqb_refl in B.
Qed.
Lemma head_at j k : DutTrace.legal init env s (S j) ->
 let st:=cycle s (S j) in clear st=false -> size st<>0 ->
 stored s (S j) (MatchF2BRead.head st)=Sent k -> context st=context (cycle s k).
Proof.
 intros L st C N W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (PhysicalPc.get _ _ H 268327 4 871 1064 ltac:(vm_compute;auto))) as B.
 change (0<=size st<16) in B.
 pose proof (proj2 (queue _ L) 0 ltac:(fold st;lia)) as R.
 rewrite Z.add_0_r,Z.mod_small in R by exact (proj1 (PhysicalPc.get _ _ H 268336 3 871 1073 ltac:(vm_compute;auto))).
 exact (R C k W).
Qed.
End Run.
End FrontCarry.

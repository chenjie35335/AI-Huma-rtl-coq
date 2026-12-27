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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .

From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutReclaim.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
Module StqFastTypeQBGrantTree.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBFire.
Inductive tree:=
 | Gate (out data select rank:link)
 | Join (out:link) (l r:tree).
Definition root t:=match t with Gate p _ _ _ | Join p _ _=>p end.
Definition driven (f:WbRobMask.lookup_fn) p w e:=
 match f (page p) (idx p) with
 | Some (RV.Eqn k v false None x) => (k =? id p) && (v =? w) && StqFastTypeQIdCert.same x (RV.resize w e)
 | _ => false end.
Definition widthb (f:WbRobMask.lookup_fn) p w:=
 match f (page p) (idx p) with
 | Some (RV.Eqn k v _ None _) => (k =? id p) && (v =? w)
 | _ => false end.
Fixpoint check f branch t:=match t with
 | Gate out data select rank =>
   widthb f rank 1 && widthb f data 32 && driven f select 1 (both (op branch) (op rank)) &&
   driven f out 32 (both (op data) (dup32 (op select)))
 | Join out l r => check f branch l && check f branch r &&
   driven f out 32 (either (op (root l)) (op (root r)))
 end.
Section Valid.
Context (ps:list nat).
Local Notation db := (WbRobMask.cache ps).
Lemma width_sound p w : widthb db p w=true -> atwidth p w.
Proof.
 unfold widthb. rewrite WbRobMask.cache_ok. unfold atwidth,located.
 destruct (row_at cells _ _) as [[k v f [a|] x]|];try discriminate.
 rewrite andb_true_iff,!Z.eqb_eq. auto.
Qed.
Lemma sound p w e : driven db p w e=true -> drives p w e.
Proof.
 unfold driven. rewrite WbRobMask.cache_ok. unfold drives.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (StqFastTypeQIdCert.sound _ _ X).
Qed.
Context {d st} (H:observed d st).
Lemma dead branch t : PhysicalGuard.read d st (id branch) false -> check db branch t=true ->
 models d st 32 (op (root t)) (fun _=>false).
Proof.
 intro V. induction t as [out data select rank|out l L r R];cbn [check root];rewrite !andb_true_iff.
 - intros [[[A B] C] D].
   pose proof (gate_and d st H _ _ _ _ _ _ _ (sound _ _ _ C) V
      (tap_bit _ _ H _ _ _ (width_sound _ _ A))) as G.
   pose proof (fill32 (d:=d) (st:=st) (op select) false G) as Mask.
   pose proof (conjunction _ _ _ _ _ _ _ (from_good d st 32 (op data) _
      (PhysicalPc.get _ _ H _ _ _ _ (width_sound _ _ B))) Mask) as [z [T X]].
   refine (relay _ _ _ 32 _ _ H ltac:(lia) (sound _ _ _ D) _).
   exists z. split;[assumption|]. intros k K. rewrite X, andb_false_r by lia. reflexivity.
 - intros [[A B] C]. exact (relay d st _ 32 _ _ H ltac:(lia) (sound _ _ _ C)
    (disjunction _ _ _ _ _ _ _ (L A) (R B))).
Qed.
Lemma branch_valid i branch predicate t k : (i<8)%nat -> 0<=k<32 ->
 root t=grant i -> widthb db predicate 1=true ->
 driven db branch 1 (both (op predicate) (op (entry i)))=true ->
 check db branch t=true -> tag st i k=true -> flag st (id (entry i))=true.
Proof.
 intros I K E A B C T. destruct (StqFastTypeQBPack.links _ I) as [P _].
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ (sound _ _ _ B)
  (tap_bit _ _ H _ _ _ (width_sound _ _ A)) (tap_bit _ _ H _ _ _ P)) as G.
 destruct (flag st (id (entry i)));[reflexivity|]. rewrite andb_false_r in G.
 destruct (dead _ _ G C) as [z [Z0 U]]. unfold tag in T. rewrite <-E in T.
 assert (W:atwidth (root t) 32).
 { destruct t;cbn [check root] in *;apply andb_true_iff in C as [_ D];exact (ReadZero.width_of _ _ _ (sound _ _ _ D)). }
 pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ W)) as J.
 change (rd d st (id (root t))=value 32 z) in Z0. rewrite J in Z0.
 inversion Z0;subst. rewrite (U _ K) in T. discriminate T.
Qed.
End Valid.
End StqFastTypeQBGrantTree.

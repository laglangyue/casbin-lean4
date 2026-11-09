# 严格授权接口与形式化证明

`Casbin.Verified.Enforcer` 提供精确匹配 ACL、基础 RBAC 和严格域隔离。它的授权请求直接交给 `Casbin.Verified.Engine.decide`；该函数的性质由 Lean 内核检查。通用 `Casbin.Enforcer` 继续提供完整 matcher 和运行功能。

## 运行

```lean
import Casbin
open Casbin

def main : IO Unit := do
  let strict ← Verified.Enforcer.fromFiles
    "examples/rbac_model.conf" "examples/rbac_policy.csv"
  match strict.enforceEx ["alice", "data2", "write"] with
  | .ok decision => IO.println (repr decision)
  | .error error => throw (IO.userError error)
```

```sh
lake build
lake test
lake env lean Test/ProofAudit.lean
python3 scripts/run-lean.py lean-examples/Verified.lean
```

加载文本用 `Verified.Enforcer.fromText modelText policyText`。已有通用执行器可以用 `Verified.Enforcer.ofEnforcer source` 转换成不可变快照；策略更新后重新转换，旧快照保留原来的决定。加载或转换不受支持的配置返回 `Except.error`，请求字段数量错误也返回错误。

## 支持的模型

只接受单一 `r`、`p`、`e`、`m` 定义，以及 RBAC 可选的 `g`。所有模型使用：

```ini
[policy_effect]
e = some(where (p.eft == allow))
```

无域模型的请求和策略字段均为 `sub, obj, act`；有域模型均为 `sub, dom, obj, act`。策略没有 `eft` 字段，每条记录都是允许权限。

| 模式 | 角色定义 | matcher |
| --- | --- | --- |
| ACL | 无 | `r.sub == p.sub && r.obj == p.obj && r.act == p.act` |
| RBAC | `g = _, _` | `g(r.sub, p.sub) && r.obj == p.obj && r.act == p.act` |
| 域 ACL | 无 | `r.sub == p.sub && r.dom == p.dom && r.obj == p.obj && r.act == p.act` |
| 域 RBAC | `g = _, _, _` | `g(r.sub, p.sub, r.dom) && r.dom == p.dom && r.obj == p.obj && r.act == p.act` |

加载器比较解析后的表达式树。空格、注释、续行可以使用；改变条件顺序或结合方式的等价表达式需要改为上表形式。资源、动作、角色名和域名都是原样字符串，`*` 等字符也只表示字面值。

有域策略形如 `p, reader, tenant1, report, read`，角色形如 `g, alice, reader, tenant1`。继承的每条边都必须属于请求的同一域；不能把不同域的角色边拼成路径。`none` 和 `some ""` 也属于不同的域。

转换会拒绝通配符 matcher、deny/priority 效果、动态 `eval`、ABAC、自定义函数/effector/角色管理器、时间和其他条件角色、约束、命名模型、字段覆盖、独立角色快照、JSON 自动解码以及关闭授权检查的配置。多余的角色参数也会被拒绝。

## 已证明的性质

有 24 个手写定理，分为核心算法和公共接口两部分。下表列出主要性质；辅助定理处理角色扩展、域过滤和路径变换。

| 性质 | Lean 定理 | 含义 |
| --- | --- | --- |
| 授权依据 | `allow_iff_matching_permission`、`acl_allow_iff` | 允许当且仅当存在同域、同资源、同动作且主体匹配的已有策略 |
| RBAC 正确性 | `reachable_iff_path`、`hasLink_iff_path`、`rbac_allow_iff` | 计算出的继承关系恰好对应已记录角色边构成的有界路径 |
| 默认拒绝 | `deny_without_matching_permission`、`empty_policy_denies` | 没有匹配策略必然拒绝；空策略对所有请求均拒绝 |
| 解释可信 | `explanation_is_matching_policy` | 返回的解释一定是输入策略中的一条，且满足授权条件 |
| 域隔离 | `foreign_role_no_effect`、`foreign_permission_no_effect`、`domain_noninterference` | 其他域的角色和策略不会改变当前域的决定及解释 |
| 删除不扩大权限 | `permissions_subset_no_escalation`、`roles_subset_no_escalation` | 只删除权限或角色边不能产生原本没有的允许结果 |
| 深度单调性 | `hasLink_depth_monotone`、`rbac_depth_monotone` | 在其他输入固定时，增加继承深度不会撤销已有允许结果 |
| 接口对应 | `enforceEx_eq_kernel`、`enforce_eq_kernel`、`enforce_allow_iff` | 公共字符串接口成功解码后的决定与证明中的决策函数一致 |
| 请求处理 | `decodeRequest_roundtrip`、`enforce_rejects_invalid_request` | 类型化请求可以原样转换并解码，错误请求返回错误 |

这些定理对任意有限策略列表、角色图、字符串和自然数深度成立。证明不是枚举测试请求。角色查找包含主体自身；`maxHierarchyDepth = 0` 仍允许主体直接使用自己的权限。默认最多经过 10 条角色边，转换时保留原执行器的配置；性质针对该深度以内的路径，不保证发现任意长的继承关系。递归通过自然数深度递减，循环角色图也会终止。

`Engine`、`Request`、`Permission` 和 `RoleLink` 还可用于直接构造类型化内核。证明直接使用实际运行的 `decide` 和 `reachable` 定义，不需要调用方提供证明才能运行授权；定理不会增加运行时权限判断的步骤。

## 证明审计与测试

`Test/ProofAudit.lean` 遍历 `Casbin.Verified` 下的公开和私有定理并检查传递依赖，只允许 Lean 标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。它拒绝 `sorryAx`、`native_decide` 引入的额外公理和自定义公理，并拒绝该命名空间中新增的未证明公理。当前共审计 90 个定理，包含 Lean 自动生成的辅助定理。`lake test` 的构建阶段和 Linux/macOS CI 都执行审计。

运行测试同时检查：

- 四种模型、解释顺序、CSV 转义、空字段、空策略、循环角色、深度边界、跨域路径、快照更新及未覆盖配置的拒绝。
- 三个名字上的全部 512 个有向角色图、深度 0–3，共 30,720 次与通用 Lean 执行器的角色关系和决定/解释对照。
- Go 参考数据中符合严格模式的 10 组、1,502 次请求，比较允许结果和解释；通用执行器仍运行全部 33 组、5,282 次请求。

## 证明边界

已证明的是精确匹配、allow-only、有界角色路径和同域过滤下的授权内核，以及公共请求接口调用该内核的对应关系。CONF/CSV 解析、模型识别、策略转换和文件 IO 目前通过测试验证，尚未证明其与文本或 Go 实现的整体等价性。

严格模式对空策略始终拒绝，即使请求的所有字段都是空字符串。通用执行器为兼容 Go 的请求 matcher 会在空策略时求值一个空值策略；严格模式不采用这条路径。两种接口不能对所有输入无条件互换。

ABAC、任意 matcher、通配符、deny/priority、外部回调、时间条件、缓存、并发、事务、持久化和网络同步尚未纳入本阶段证明。Lean 编译器、原生执行环境和外部系统也属于证明之外的可信基础。项目因此提供了一个可运行、带核心安全性质证明的严格接口；没有声称完整 Casbin 移植的所有行为均已形式化验证。

// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.InteropServices;
using System.Text.Json;
using Regorus.Internal;

#nullable enable
namespace Regorus
{
    /// <summary>
    /// Represents a compiled RVM program.
    /// </summary>
    public unsafe sealed class Program : SafeHandleWrapper
    {
        internal Program(RegorusProgramHandle handle)
            : base(handle, nameof(Program))
        {
        }

        /// <summary>
        /// Create an empty program.
        /// </summary>
        public static Program CreateEmpty()
        {
            return new Program(RegorusProgramHandle.Create());
        }

        /// <summary>
        /// Compile an RVM program from modules and entry points.
        /// </summary>
        public static Program CompileFromModules(string dataJson, IEnumerable<PolicyModule> modules, IEnumerable<string> entryPoints)
        {
            if (modules is null)
            {
                throw new ArgumentNullException(nameof(modules));
            }

            if (entryPoints is null)
            {
                throw new ArgumentNullException(nameof(entryPoints));
            }

            return CompileFromModules(dataJson, modules.ToArray(), entryPoints.ToArray());
        }

        /// <summary>
        /// Compile an RVM program from modules and entry points.
        /// </summary>
        public static Program CompileFromModules(string dataJson, IReadOnlyList<PolicyModule> modules, IReadOnlyList<string> entryPoints)
        {
            return CompileFromModulesInner(dataJson, modules, entryPoints, hostAwaitBuiltins: null);
        }

        /// <summary>
        /// Compile an RVM program from an engine instance and entry points.
        /// </summary>
        public static Program CompileFromEngine(Engine engine, IEnumerable<string> entryPoints)
        {
            if (engine is null)
            {
                throw new ArgumentNullException(nameof(engine));
            }
            if (entryPoints is null)
            {
                throw new ArgumentNullException(nameof(entryPoints));
            }

            return CompileFromEngine(engine, entryPoints.ToArray());
        }

        /// <summary>
        /// Compile an RVM program from an engine instance and entry points.
        /// </summary>
        public static Program CompileFromEngine(Engine engine, IReadOnlyList<string> entryPoints)
        {
            if (engine is null)
            {
                throw new ArgumentNullException(nameof(engine));
            }

            if (entryPoints is null)
            {
                throw new ArgumentNullException(nameof(entryPoints));
            }

            if (entryPoints.Count == 0)
            {
                throw new ArgumentException("At least one entry point is required.", nameof(entryPoints));
            }

            using var pinnedEntryPoints = ModuleMarshalling.PinUtf8Strings(entryPoints);

            return engine.UseHandleForInterop(enginePtr =>
            {
                fixed (IntPtr* entryPtr = pinnedEntryPoints.Buffer)
                {
                    var result = API.regorus_engine_compile_program_with_entrypoints(
                        (RegorusEngine*)enginePtr,
                        (byte**)entryPtr,
                        (UIntPtr)pinnedEntryPoints.Length);

                    return GetProgramResult(result);
                }
            });
        }

        /// <summary>
        /// Validate that the native builtins emitted in this program are allowed by the policy.
        /// </summary>
        /// <param name="policy">The exact registered native builtin names to disable.</param>
        /// <exception cref="ArgumentNullException">Thrown when <paramref name="policy"/> is null.</exception>
        /// <exception cref="InvalidOperationException">Thrown when the program emits a disabled builtin.</exception>
        /// <exception cref="NotSupportedException">Thrown when a non-empty policy is requested from an older native library.</exception>
        public void ValidateBuiltinPolicy(RvmBuiltinPolicy policy)
        {
            if (policy is null)
            {
                throw new ArgumentNullException(nameof(policy));
            }

            var disabledBuiltins = policy.DisabledBuiltins;
            using var pinnedDisabledBuiltins = Utf8Marshaller.Pin(JsonSerializer.Serialize(disabledBuiltins));
            try
            {
                UseHandle(programPtr =>
                {
                    CheckAndDropResult(API.regorus_program_validate_builtin_policy(
                        (RegorusProgram*)programPtr,
                        pinnedDisabledBuiltins.Pointer));
                    return 0;
                });
            }
            catch (EntryPointNotFoundException) when (disabledBuiltins.Count == 0)
            {
                // An empty policy is allow-all, which is also the legacy native behavior.
            }
            catch (EntryPointNotFoundException error)
            {
                throw new NotSupportedException(
                    "The native library does not support RVM program builtin validation. Update the native library together with the managed binding.",
                    error);
            }
        }

        /// <summary>
        /// Compile an RVM program from modules, entry points, and registered host-awaitable builtins.
        /// </summary>
        /// <param name="hostAwaitBuiltins">Registrations with required input argument counts.</param>
        /// <remarks>
        /// Newly compiled registered calls pass an ordered array of input values to the host.
        /// The optional Rego output parameter is not included in the declared count.
        /// </remarks>
        public static Program CompileFromModules(string dataJson, IReadOnlyList<PolicyModule> modules, IReadOnlyList<string> entryPoints, IReadOnlyList<HostAwaitBuiltin> hostAwaitBuiltins)
        {
            if (hostAwaitBuiltins is null)
            {
                throw new ArgumentNullException(nameof(hostAwaitBuiltins));
            }

            return CompileFromModulesInner(dataJson, modules, entryPoints, hostAwaitBuiltins);
        }

        private static Program CompileFromModulesInner(string dataJson, IReadOnlyList<PolicyModule> modules, IReadOnlyList<string> entryPoints, IReadOnlyList<HostAwaitBuiltin>? hostAwaitBuiltins)
        {
            if (modules is null)
            {
                throw new ArgumentNullException(nameof(modules));
            }

            if (entryPoints is null)
            {
                throw new ArgumentNullException(nameof(entryPoints));
            }

            if (entryPoints.Count == 0)
            {
                throw new ArgumentException("At least one entry point is required.", nameof(entryPoints));
            }

            using var pinnedModules = ModuleMarshalling.PinPolicyModules(modules);
            using var pinnedEntryPoints = ModuleMarshalling.PinUtf8Strings(entryPoints);

            var hostAwaitBuiltinsOrEmpty = hostAwaitBuiltins ?? Array.Empty<HostAwaitBuiltin>();
            return Utf8Marshaller.WithUtf8(dataJson, dataPtr =>
            {
                fixed (RegorusPolicyModule* modulesPtr = pinnedModules.Buffer)
                fixed (IntPtr* entryPtr = pinnedEntryPoints.Buffer)
                {
                    RegorusResult result;
                    if (hostAwaitBuiltinsOrEmpty.Count == 0)
                    {
                        // No host-await builtins: use the original FFI entry point so an
                        // app updating only the managed package against an older native
                        // library (without the host-await symbol) stays binary-compatible
                        // instead of hitting EntryPointNotFoundException.
                        result = API.regorus_program_compile_from_modules(
                            (byte*)dataPtr,
                            modulesPtr,
                            (UIntPtr)pinnedModules.Length,
                            (byte**)entryPtr,
                            (UIntPtr)pinnedEntryPoints.Length);
                    }
                    else
                    {
                        using var pinnedBuiltins = ModuleMarshalling.PinHostAwaitBuiltins(hostAwaitBuiltinsOrEmpty);
                        fixed (RegorusHostAwaitBuiltin* builtinsPtr = pinnedBuiltins.Buffer)
                        {
                            result = API.regorus_program_compile_from_modules_with_host_await(
                                (byte*)dataPtr,
                                modulesPtr,
                                (UIntPtr)pinnedModules.Length,
                                (byte**)entryPtr,
                                (UIntPtr)pinnedEntryPoints.Length,
                                builtinsPtr,
                                (UIntPtr)pinnedBuiltins.Length,
                                (UIntPtr)sizeof(RegorusHostAwaitBuiltin));
                        }
                    }

                    return GetProgramResult(result);
                }
            });
        }

        /// <summary>
        /// Deserialize an RVM program from binary format.
        /// </summary>
        public static Program DeserializeBinary(byte[] data, out bool isPartial)
        {
            if (data is null)
            {
                throw new ArgumentNullException(nameof(data));
            }

            byte partialFlag = 0;
            fixed (byte* dataPtr = data)
            {
                var result = API.regorus_program_deserialize_binary(dataPtr, (UIntPtr)data.Length, &partialFlag);
                var program = GetProgramResult(result);
                isPartial = partialFlag != 0;
                return program;
            }
        }

        /// <summary>
        /// Serialize the program to binary format.
        /// </summary>
        public byte[] SerializeBinary()
        {
            return UseHandle(programPtr =>
            {
                var result = API.regorus_program_serialize_binary((RegorusProgram*)programPtr);
                return ExtractBuffer(result);
            });
        }

        /// <summary>
        /// Generate a readable assembly listing.
        /// </summary>
        public string? GenerateListing()
        {
            return UseHandle(programPtr =>
            {
                return CheckAndDropResult(API.regorus_program_generate_listing((RegorusProgram*)programPtr));
            });
        }

        /// <summary>
        /// Get the builtin names recorded in this program, in table order.
        /// Registered host-await builtins are not included.
        /// </summary>
        public IReadOnlyList<string> GetBuiltinNames()
        {
            return UseHandle(programPtr =>
            {
                var json = CheckAndDropResult(
                    API.regorus_program_get_builtin_names((RegorusProgram*)programPtr));
                if (json is null)
                {
                    throw new InvalidOperationException("Native library returned no builtin names.");
                }

                var names = JsonSerializer.Deserialize<string[]>(json);
                if (names is null || names.Any(name => name is null))
                {
                    throw new InvalidOperationException("Native library returned invalid builtin names.");
                }

                return Array.AsReadOnly(names);
            });
        }

        private static Program GetProgramResult(RegorusResult result)
        {
            try
            {
                if (result.status != RegorusStatus.Ok)
                {
                    var message = Utf8Marshaller.FromUtf8(result.error_message);
                    throw result.status.CreateException(message);
                }

                if (result.data_type != RegorusDataType.Pointer || result.pointer_value == null)
                {
                    throw new Exception("Expected program pointer but got different data type");
                }

                var handle = RegorusProgramHandle.FromPointer((IntPtr)result.pointer_value);
                return new Program(handle);
            }
            finally
            {
                API.regorus_result_drop(result);
            }
        }

        private static string? CheckAndDropResult(RegorusResult result)
        {
            return ResultHelpers.GetStringResult(result);
        }

        private static byte[] ExtractBuffer(RegorusResult result)
        {
            RegorusBuffer* buffer = null;
            try
            {
                if (result.status != RegorusStatus.Ok)
                {
                    var message = Utf8Marshaller.FromUtf8(result.error_message);
                    throw result.status.CreateException(message);
                }

                if (result.data_type != RegorusDataType.Pointer || result.pointer_value == null)
                {
                    throw new Exception("Expected buffer pointer but got different data type");
                }

                buffer = (RegorusBuffer*)result.pointer_value;
                var length = checked((int)buffer->len);
                var data = new byte[length];
                if (length > 0)
                {
                    Marshal.Copy((IntPtr)buffer->data, data, 0, length);
                }
                return data;
            }
            finally
            {
                if (buffer != null)
                {
                    API.regorus_buffer_drop(buffer);
                }
                API.regorus_result_drop(result);
            }
        }
    }
}
